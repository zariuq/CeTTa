#define _POSIX_C_SOURCE 200809L
#include "export.h"
#include "macro.h"
#include "native.h"
#include "table.h"

#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

/* A cesta-export/1 manifest selects concrete instances of module definitions
   and publishes them as one ordinary C header:

     (cesta-export/1
       (header CT_SIZES_H)
       (profile gnu11)
       (include <stdint.h>)
       (use "Sizes.module" Checked)
       (function ct_doubled_capacity_u32 DoubledCapacity (count uint32_t)
         (doc "..."))
       (macro ct_probe Probe (doc "...")))

   The header is assembled as a native-c/1 document and printed by the same
   route as any Cesta unit; the native compiler still owns preprocessing. */

static bool head(const CeAtom *a, const char *name) {
    return a->kind == CE_ATOM_LIST && a->len && a->items[0]->kind == CE_ATOM_SYMBOL &&
        ce_is(a->items[0]->text,name);
}
static CeAtom *sym(CeArena *a, const char *text) {
    return ce_atom_new(a,CE_ATOM_SYMBOL,ce_cstr(a,text),0);
}
static CeAtom *txt(CeArena *a, CeText text) {
    return ce_atom_new(a,CE_ATOM_TEXT,ce_text(a,text.data,text.len),0);
}
static CeAtom *form(CeArena *a, const char *name, size_t n) {
    CeAtom *atom = ce_atom_new(a,CE_ATOM_LIST,(CeText){0},n+1);
    atom->items[0] = sym(a,name); return atom;
}
static CeText printf_text(CeArena *a, const char *format, CeText value) {
    size_t n = strlen(format)+value.len+1; char *buffer = ce_alloc(a,n);
    snprintf(buffer,n,format,(int)value.len,value.data);
    return (CeText){(unsigned char *)buffer,strlen(buffer)};
}
static bool c_identifier(CeText name) {
    if (!name.len) return false;
    for (size_t i = 0; i < name.len; ++i) {
        unsigned c = name.data[i];
        if (!(c == '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (i && c >= '0' && c <= '9')))
            return false;
    }
    return true;
}

typedef struct {
    CeAtom **items; size_t len;
} Items;
static void push(Items *items, CeAtom *atom) {
    items->items = ce_resize(items->items,items->len+1,sizeof(*items->items));
    items->items[items->len++] = atom;
}
/* Atoms own arena storage; build them at their final length. */
static CeAtom *list_of(CeArena *a, const char *name, const Items *items) {
    CeAtom *atom = form(a,name,items->len);
    for (size_t i = 0; i < items->len; ++i) atom->items[i+1] = items->items[i];
    return atom;
}
static void push_unique(CeText **names, size_t *len, CeText name) {
    for (size_t i = 0; i < *len; ++i) if (ce_equal((*names)[i],name)) return;
    *names = ce_resize(*names,*len+1,sizeof(**names)); (*names)[(*len)++] = name;
}
static bool reserve_declaration(CeText **names, size_t *len, CeText name, size_t offset, CeError *error) {
    for (size_t i = 0; i < *len; ++i)
        if (ce_equal((*names)[i],name))
            return ce_error(error,offset,"duplicate C declaration %.*s",(int)name.len,name.data);
    *names = ce_resize(*names,*len+1,sizeof(**names)); (*names)[(*len)++] = name;
    return true;
}

static bool relative_path(CeArena *a, const char *spec, CeText name, const char **out) {
    char *path = ce_alloc(a,name.len+1); memcpy(path,name.data,name.len); path[name.len] = 0;
    if (path[0] == '/') { *out = path; return true; }
    const char *slash = strrchr(spec,'/');
    if (!slash) { *out = path; return true; }
    size_t prefix = (size_t)(slash-spec)+1; char *full = ce_alloc(a,prefix+name.len+1);
    memcpy(full,spec,prefix); memcpy(full+prefix,name.data,name.len); full[prefix+name.len] = 0;
    *out = full; return true;
}

static bool write_atomically(const char *path, CeText text, CeError *error) {
    size_t n = strlen(path)+16; char *temporary = malloc(n);
    if (!temporary) return ce_error(error,0,"cannot allocate output path");
    snprintf(temporary,n,"%s.tmp%ld",path,(long)getpid());
    FILE *file = fopen(temporary,"wb");
    bool ok = file && fwrite(text.data,1,text.len,file) == text.len;
    if (file) ok = fclose(file) == 0 && ok;
    if (ok && rename(temporary,path)) ok = false;
    if (!ok) { remove(temporary); ce_error(error,0,"cannot write %s: %s",path,strerror(errno)); }
    free(temporary); return ok;
}

/* A counter table is structured rows, (ID NAME "spelling"), with a dense
   profile: IDs run 0..n-1 in order, and names and spellings are unique. One
   table yields the enumeration and, separately, the spelling array. */
typedef struct { size_t id; CeText name, spelling; } TableRow;
typedef struct {
    CeText type, prefix, count, names;
    TableRow *rows; size_t len;
    const CeAtom *generic;
} Table;

static bool table_symbol(const CeAtom *a, const char *field, CeText *out, CeError *error) {
    if (!head(a,field) || a->len != 2 || a->items[1]->kind != CE_ATOM_SYMBOL)
        return ce_error(error,a->offset,"table field %s requires one symbol",field);
    *out = a->items[1]->text; return true;
}
static CeText c_prefixed_case(CeArena *arena, CeText prefix, CeText suffix, bool upper) {
    unsigned char *name = ce_alloc(arena,prefix.len+suffix.len+1);
    if (prefix.len) memcpy(name,prefix.data,prefix.len);
    for (size_t i = 0; i < suffix.len; ++i) {
        unsigned c = suffix.data[i];
        if (upper && c >= 'a' && c <= 'z') c = c-'a'+'A';
        name[prefix.len+i] = (unsigned char)c;
    }
    return (CeText){name,prefix.len+suffix.len};
}
static CeText c_prefixed(CeArena *arena, CeText prefix, CeText suffix) {
    return c_prefixed_case(arena,prefix,suffix,false);
}
static bool c_prefixed_name(CeArena *arena, CeText prefix, CeText suffix) {
    return ce_table_c_name(c_prefixed(arena,prefix,suffix));
}
static bool read_table(CeArena *arena, const char *spec, const CeAtom *item, Table *table, CeError *error) {
    const char *path; CeText source; CeAtom *data;
    if (item->len != 2 || item->items[1]->kind != CE_ATOM_TEXT)
        return ce_error(error,item->offset,"table export requires a data filename");
    if (!relative_path(arena,spec,item->items[1]->text,&path) || !ce_read_file(arena,path,&source,error) ||
        !ce_atom_read(arena,source,&data,error)) { if (!error->offset) error->offset = item->offset; return false; }
    if (!head(data,"cesta-counters/1") || data->len != 7)
        return ce_error(error,data->offset,"counter data requires (cesta-counters/1 (enum T) (prefix P) (count C) (names N) (profile dense) (rows ...))");
    if (!table_symbol(data->items[1],"enum",&table->type,error) || !table_symbol(data->items[2],"prefix",&table->prefix,error) ||
        !table_symbol(data->items[3],"count",&table->count,error) || !table_symbol(data->items[4],"names",&table->names,error))
        return false;
    CeText profile;
    if (!table_symbol(data->items[5],"profile",&profile,error)) return false;
    if (!ce_is(profile,"dense")) return ce_error(error,data->items[5]->offset,"counter tables declare the dense profile");
    const CeAtom *rows = data->items[6];
    if (!head(rows,"rows") || rows->len < 2) return ce_error(error,rows->offset,"counter data requires nonempty (rows ...)");
    if (!ce_table_c_name(table->type) || !c_identifier(table->prefix) || !c_identifier(table->count) ||
        !c_prefixed_name(arena,table->prefix,table->count) || !ce_table_c_name(table->names))
        return ce_error(error,data->offset,"counter data names must be C identifiers");
    table->len = rows->len-1; table->rows = ce_alloc(arena,table->len*sizeof(*table->rows));
    CeAtom *bundle = form(arena,"cesta-tables/1",1);
    CeAtom *decl = form(arena,"Table",7);
    bundle->items[1] = decl; decl->items[1] = sym(arena,"Counters");
    CeAtom *columns = form(arena,"Columns",3);
    const char *names[] = {"id","name","spelling"}, *types[] = {"Nat","Text","Text"};
    for (size_t i = 0; i < 3; ++i) {
        CeAtom *column = form(arena,"Column",2);
        column->items[1] = sym(arena,names[i]); column->items[2] = sym(arena,types[i]);
        columns->items[i+1] = column;
    }
    decl->items[2] = columns;
    const char *keys[] = {"Key","Unique","Unique","Dense"};
    const char *values[] = {"id","name","spelling","id"};
    for (size_t i = 0; i < 4; ++i) {
        CeAtom *key = form(arena,keys[i],1); key->items[1] = sym(arena,values[i]); decl->items[i+3] = key;
    }
    CeAtom *shared_rows = form(arena,"Rows",table->len); decl->items[7] = shared_rows;
    for (size_t i = 0; i < table->len; ++i) {
        const CeAtom *row = rows->items[i+1]; TableRow *r = &table->rows[i];
        if (row->kind != CE_ATOM_LIST || row->len != 3 || row->items[0]->kind != CE_ATOM_SYMBOL ||
            row->items[1]->kind != CE_ATOM_SYMBOL || row->items[2]->kind != CE_ATOM_TEXT)
            return ce_error(error,row->offset,"row requires (ID NAME \"spelling\")");
        r->name = row->items[1]->text; r->spelling = row->items[2]->text;
        if (!c_identifier(r->name)) return ce_error(error,row->offset,"row name must be a C identifier suffix");
        if (!c_prefixed_name(arena,table->prefix,r->name))
            return ce_error(error,row->offset,"row name must produce a C declaration identifier");
        if (ce_equal(r->name,table->count)) return ce_error(error,row->offset,"row name collides with the count");
        for (size_t k = 0; k < r->spelling.len; ++k) {
            unsigned c = r->spelling.data[k];
            if (c < 32 || c > 126 || c == '"' || c == '\\')
                return ce_error(error,row->offset,"row spelling must be printable ASCII without quotes or backslashes");
        }
        CeAtom *shared = form(arena,"Row",3); shared->offset = row->offset;
        for (size_t k = 0; k < 3; ++k) shared->items[k+1] = k == 1 ? txt(arena,row->items[k]->text) : row->items[k];
        shared_rows->items[i+1] = shared;
    }
    CeTables shared;
    if (!ce_tables_read(arena,bundle,&shared,error)) return false;
    table->generic = bundle;
    for (size_t i = 0; i < table->len; ++i) table->rows[i].id = i;

    return true;
}
static CeAtom *table_enum(CeArena *arena, const Table *table) {
    char *text = NULL; size_t length = 0; FILE *file = open_memstream(&text,&length);
    if (!file) return NULL;
    fputs("typedef enum {\n",file);
    for (size_t i = 0; i < table->len; ++i)
        fprintf(file,"  %.*s%.*s = %zu,\n",(int)table->prefix.len,table->prefix.data,
                (int)table->rows[i].name.len,table->rows[i].name.data,table->rows[i].id);
    fprintf(file,"  %.*s%.*s = %zu\n} %.*s;",(int)table->prefix.len,table->prefix.data,
            (int)table->count.len,table->count.data,table->len,(int)table->type.len,table->type.data);
    if (fclose(file)) { free(text); return NULL; }
    CeAtom *block = form(arena,"native",1); block->items[1] = txt(arena,ce_text(arena,text,length));
    free(text); return block;
}
static CeAtom *table_names(CeArena *arena, const Table *table) {
    char *text = NULL; size_t length = 0; FILE *file = open_memstream(&text,&length);
    if (!file) return NULL;
    fprintf(file,"static const char *const %.*s[%.*s%.*s] = {\n",(int)table->names.len,table->names.data,
            (int)table->prefix.len,table->prefix.data,(int)table->count.len,table->count.data);
    for (size_t i = 0; i < table->len; ++i) {
        fprintf(file,"  [%.*s%.*s] = \"",(int)table->prefix.len,table->prefix.data,
                (int)table->rows[i].name.len,table->rows[i].name.data);
        /* Escape question marks so translation-phase trigraph replacement
           cannot change a printable spelling in C11. */
        for (size_t j = 0; j < table->rows[i].spelling.len; ++j) {
            unsigned c = table->rows[i].spelling.data[j];
            if (c == '?') fputc('\\',file);
            fputc((int)c,file);
        }
        fputs("\",\n",file);
    }
    fputs("};",file);
    if (fclose(file)) { free(text); return NULL; }
    CeAtom *block = form(arena,"native",1); block->items[1] = txt(arena,ce_text(arena,text,length));
    free(text); return block;
}

typedef struct {
    const char *path;
    CeText table, column, id_column, type_name, prefix;
    bool is_field_enum, upper;
} ExportedEnum;

typedef struct {
    ExportedEnum *items;
    size_t len;
} ExportedEnums;

static void record_exported_enum(ExportedEnums *enums, ExportedEnum info) {
    enums->items = ce_resize(enums->items,enums->len+1,sizeof(*enums->items));
    enums->items[enums->len++] = info;
}

static const ExportedEnum *find_exported_enum(const ExportedEnums *enums, const char *path,
                                              CeText table, CeText column, bool field_enum) {
    for (size_t i = enums->len; i > 0; --i) {
        const ExportedEnum *e = &enums->items[i-1];
        if (e->is_field_enum != field_enum) continue;
        if (strcmp(e->path,path) || !ce_equal(e->table,table)) continue;
        if (ce_equal(e->column,column)) return e;
    }
    return NULL;
}

/* Generic projections share the checked table schema with counter and operation data. */
static bool table_export(CeArena *arena, const char *spec, const CeAtom *item, FILE *plan,
                         CeText **declared, size_t *ndeclared, ExportedEnums *enums,
                         CeText *exported, CeAtom **out, CeError *error) {
    const char *path;
    if (item->len < 4 || item->items[1]->kind != CE_ATOM_TEXT || item->items[2]->kind != CE_ATOM_SYMBOL ||
        !relative_path(arena,spec,item->items[1]->text,&path))
        return ce_error(error,item->offset,"table export requires FILE TABLE and named options");
    CeTables bundle;
    if (!ce_tables_load(arena,path,&bundle,error)) return false;
    const CeTable *table = ce_tables_find(&bundle,item->items[2]->text);
    if (!table) return ce_error(error,item->offset,"export names an unknown table");
    CeText name = {0}, prefix = {0}, count = {0};
    size_t id = SIZE_MAX, label = SIZE_MAX, ncolumns = table->ncolumns;
    size_t *columns = ce_alloc(arena,(table->ncolumns+item->len+1)*sizeof(*columns));
    for (size_t i = 0; i < ncolumns; ++i) columns[i] = i;
    size_t *where = ce_alloc(arena,item->len*sizeof(*where));
    const CeAtom **values = ce_alloc(arena,item->len*sizeof(*values)); size_t nwhere = 0;
    bool is_enum = head(item,"table-enum"), is_names = head(item,"table-names");
    bool seen[9] = {0};
    const char *const options[] = {"enum","array","macro","prefix","count","id","name","text","columns","where"};
    for (size_t i = 3; i < item->len; ++i) {
        const CeAtom *a = item->items[i]; size_t option = 0;
        while (option < 10 && !head(a,options[option])) ++option;
        if (option == 10) return ce_error(error,a->offset,"unknown table export option");
        if (option < 9 && seen[option]) return ce_error(error,a->offset,"table export repeats an option");
        if (option < 9) seen[option] = true;
        if (option <= 4) {
            if (a->len != 2 || a->items[1]->kind != CE_ATOM_SYMBOL || !c_identifier(a->items[1]->text))
                return ce_error(error,a->offset,"export name requires one C identifier");
            if (option != 3 && !ce_table_c_name(a->items[1]->text))
                return ce_error(error,a->offset,"export name requires a C declaration identifier");
            if (option <= 2) {
                if ((is_enum && option != 0) || (is_names && option != 1) || (!is_enum && !is_names && option != 2) || name.len)
                    return ce_error(error,a->offset,"export name option does not match its projection");
                name = a->items[1]->text;
            } else if (option == 3) prefix = a->items[1]->text;
            else count = a->items[1]->text;
        } else if (option <= 7) {
            if (a->len != 2 || a->items[1]->kind != CE_ATOM_SYMBOL)
                return ce_error(error,a->offset,"column option requires one column name");
            size_t column = ce_table_column(table,a->items[1]->text);
            if (column == SIZE_MAX) return ce_error(error,a->offset,"export names an unknown column");
            if (option == 5) id = column;
            else {
                if (label != SIZE_MAX) return ce_error(error,a->offset,"export repeats its label column");
                label = column;
            }
        } else if (option == 8) {
            ncolumns = a->len-1; columns = ce_alloc(arena,(ncolumns+1)*sizeof(*columns));
            for (size_t j = 0; j < ncolumns; ++j) {
                columns[j] = a->items[j+1]->kind == CE_ATOM_SYMBOL ? ce_table_column(table,a->items[j+1]->text) : SIZE_MAX;
                if (columns[j] == SIZE_MAX) return ce_error(error,a->offset,"projection names an unknown column");
            }
        } else {
            if (a->len != 3 || a->items[1]->kind != CE_ATOM_SYMBOL)
                return ce_error(error,a->offset,"filter is (where COLUMN VALUE)");
            where[nwhere] = ce_table_column(table,a->items[1]->text); values[nwhere] = a->items[2];
            if (where[nwhere] == SIZE_MAX || a->items[2]->kind == CE_ATOM_LIST)
                return ce_error(error,a->offset,"filter names an unknown column or nonscalar value");
            if (!ce_table_cell_type(&bundle,&table->columns[where[nwhere]],values[nwhere],error)) return false;
            ++nwhere;
        }
    }
    if (!name.len) return ce_error(error,item->offset,"table export requires its C name");
    if (!reserve_declaration(declared,ndeclared,name,item->offset,error)) return false;
    if ((is_enum && (seen[1] || seen[2] || seen[7] || seen[8])) ||
        (is_names && (seen[0] || seen[2] || seen[3] || seen[6] || seen[8])) ||
        (!is_enum && !is_names && (seen[0] || seen[1] || seen[3] || seen[4] || seen[5] || seen[6] || seen[7])))
        return ce_error(error,item->offset,"table export option does not apply to its projection");
    CeTable selected = *table;
    selected.rows = ce_alloc(arena,(table->nrows+1)*sizeof(*selected.rows)); selected.nrows = 0;
    for (size_t r = 0; r < table->nrows; ++r) {
        bool match = true;
        for (size_t w = 0; w < nwhere; ++w) {
            const CeAtom *cell = table->rows[r]->items[where[w]+1];
            match &= cell->kind == values[w]->kind && ce_equal(cell->text,values[w]->text);
        }
        if (match) selected.rows[selected.nrows++] = table->rows[r];
    }
    char *buffer = NULL; size_t length = 0; FILE *file = open_memstream(&buffer,&length);
    if (!file) return ce_error(error,item->offset,"cannot allocate table projection");
    bool ok = true;
    if (is_enum || is_names) {
        if (is_enum && !selected.nrows && !count.len)
            ok = ce_error(error,item->offset,"empty C enum projection requires a count enumerator");
        if (id == SIZE_MAX || label == SIZE_MAX || table->columns[id].kind != CE_COLUMN_NAT)
            ok = ce_error(error,item->offset,"enum/names export requires Nat id and label columns");
        if (is_names && ok && (nwhere || table->dense != id || table->columns[label].kind != CE_COLUMN_TEXT || !count.len || !selected.nrows))
            ok = ce_error(error,item->offset,"name array requires a nonempty unfiltered dense id, Text column and count name");
        if (is_enum && ok) fprintf(file,"typedef enum {\n");
        if (is_names && ok) fprintf(file,"static const char *const %.*s[%.*s] = {\n",(int)name.len,name.data,(int)count.len,count.data);
        for (size_t r = 0; r < selected.nrows && ok; ++r) {
            const CeAtom *num = selected.rows[r]->items[id+1], *text = selected.rows[r]->items[label+1];
            uint64_t value = 0; (void)ce_table_nat(num,&value);
            if (value > INT32_MAX) { ok = ce_error(error,num->offset,"C11 enum projection needs values representable by int; use row export for uint64 IDs"); break; }
            if (is_enum) {
                if (text->kind == CE_ATOM_LIST || !c_identifier(text->text) || !c_prefixed_name(arena,prefix,text->text)) {
                    ok = ce_error(error,text->offset,"enum suffix requires a C identifier"); break;
                }
                for (size_t k = 0; k < r; ++k)
                    if (ce_equal(selected.rows[k]->items[label+1]->text,text->text))
                        ok = ce_error(error,text->offset,"enum projection repeats an enumerator");
                if (!ok) break;
                if (!reserve_declaration(declared,ndeclared,c_prefixed(arena,prefix,text->text),text->offset,error)) {
                    ok = false; break;
                }
                if (count.len == prefix.len+text->text.len &&
                    (!prefix.len || !memcmp(count.data,prefix.data,prefix.len)) &&
                    !memcmp(count.data+prefix.len,text->text.data,text->text.len)) {
                    ok = ce_error(error,text->offset,"enum row name collides with the count"); break;
                }
                fprintf(file,"    %.*s%.*s = %" PRIu64 ",\n",(int)prefix.len,prefix.data,(int)text->text.len,text->text.data,value);
            } else {
                fprintf(file,"    [%" PRIu64 "] = ",value); ce_table_c_cell(text,&table->columns[label],file); fputs(",\n",file);
            }
        }
        if (ok && is_enum) {
            if (count.len) {
                if (selected.nrows > INT32_MAX) ok = ce_error(error,item->offset,"C11 count enumerator must fit int");
                else ok = reserve_declaration(declared,ndeclared,count,item->offset,error);
                if (ok) fprintf(file,"    %.*s = %zu\n",(int)count.len,count.data,selected.nrows);
            }
            fprintf(file,"} %.*s;\n",(int)name.len,name.data);
        } else if (ok) fputs("};\n",file);
    } else ok = ce_table_xmacro(&bundle,&selected,name,columns,ncolumns,file,error);
    if (fclose(file)) ok = ce_error(error,item->offset,"cannot finish table projection");
    if (ok) {
        if (plan) {
            ce_tables_write(&bundle,plan);
            fprintf(plan,"(cesta-table-view/1 %.*s (Columns",(int)table->name.len,table->name.data);
            for (size_t c = 0; c < ncolumns; ++c) {
                CeText n = table->columns[columns[c]].name; fprintf(plan," %.*s",(int)n.len,n.data);
            }
            fputs(") (Where",plan);
            for (size_t w = 0; w < nwhere; ++w) {
                CeText n = table->columns[where[w]].name; fprintf(plan," (%.*s ",(int)n.len,n.data);
                ce_atom_write(values[w],plan); fputc(')',plan);
            }
            fputs(") (Rows",plan);
            for (size_t r = 0; r < selected.nrows; ++r) {
                fputs(" (Row",plan);
                for (size_t c = 0; c < ncolumns; ++c) { fputc(' ',plan); ce_atom_write(selected.rows[r]->items[columns[c]+1],plan); }
                fputc(')',plan);
            }
            fputs("))\n",plan);
        }
        if (is_enum && enums && !nwhere) {
            record_exported_enum(enums,(ExportedEnum){
                .path=path,.table=table->name,.column=table->columns[label].name,
                .id_column=table->columns[id].name,.type_name=name,.prefix=prefix,
                .is_field_enum=false,.upper=false
            });
        }
        *exported = name; *out = form(arena,"native",1); (*out)->items[1] = txt(arena,ce_text(arena,buffer,length));
    }
    free(buffer); return ok;
}

/* Export a C enum directly from a table column's (Enum c0 c1 ...) type. */
static bool table_field_enum_export(CeArena *arena, const char *spec, const CeAtom *item, FILE *plan,
                                    CeText **declared, size_t *ndeclared, ExportedEnums *enums,
                                    CeText *exported, CeAtom **out, CeError *error) {
    const char *path;
    if (item->len < 5 || item->items[1]->kind != CE_ATOM_TEXT ||
        item->items[2]->kind != CE_ATOM_SYMBOL || item->items[3]->kind != CE_ATOM_SYMBOL ||
        !relative_path(arena,spec,item->items[1]->text,&path))
        return ce_error(error,item->offset,"table-field-enum requires FILE TABLE COLUMN (enum TYPE) [options]");
    CeTables bundle;
    if (!ce_tables_load(arena,path,&bundle,error)) return false;
    const CeTable *table = ce_tables_find(&bundle,item->items[2]->text);
    if (!table) return ce_error(error,item->items[2]->offset,"table-field-enum names an unknown table");
    size_t col_idx = ce_table_column(table,item->items[3]->text);
    if (col_idx == SIZE_MAX) return ce_error(error,item->items[3]->offset,"table-field-enum names an unknown column");
    const CeColumn *col = &table->columns[col_idx];
    if (col->kind != CE_COLUMN_ENUM || !col->nchoices)
        return ce_error(error,item->items[3]->offset,"table-field-enum requires an Enum column");
    CeText type_name = {0}, prefix = {0}, count = {0};
    bool upper = false, seen[4] = {0};
    for (size_t i = 4; i < item->len; ++i) {
        const CeAtom *a = item->items[i];
        if (head(a,"enum")) {
            if (seen[0] || a->len != 2 || a->items[1]->kind != CE_ATOM_SYMBOL || !ce_table_c_name(a->items[1]->text))
                return ce_error(error,a->offset,"table-field-enum (enum TYPE) requires one C declaration identifier");
            seen[0] = true; type_name = a->items[1]->text;
        } else if (head(a,"prefix")) {
            if (seen[1] || a->len != 2 || a->items[1]->kind != CE_ATOM_SYMBOL || !c_identifier(a->items[1]->text))
                return ce_error(error,a->offset,"table-field-enum (prefix P) requires one C identifier");
            seen[1] = true; prefix = a->items[1]->text;
        } else if (head(a,"count")) {
            if (seen[2] || a->len != 2 || a->items[1]->kind != CE_ATOM_SYMBOL || !ce_table_c_name(a->items[1]->text))
                return ce_error(error,a->offset,"table-field-enum (count C) requires one C declaration identifier");
            seen[2] = true; count = a->items[1]->text;
        } else if (head(a,"case")) {
            if (seen[3] || a->len != 2 || a->items[1]->kind != CE_ATOM_SYMBOL ||
                (!ce_is(a->items[1]->text,"upper") && !ce_is(a->items[1]->text,"exact")))
                return ce_error(error,a->offset,"table-field-enum (case upper|exact)");
            seen[3] = true; upper = ce_is(a->items[1]->text,"upper");
        } else return ce_error(error,a->offset,"unknown table-field-enum option");
    }
    if (!type_name.len) return ce_error(error,item->offset,"table-field-enum requires (enum TYPE)");
    if (!reserve_declaration(declared,ndeclared,type_name,item->offset,error)) return false;
    char *buffer = NULL; size_t length = 0; FILE *file = open_memstream(&buffer,&length);
    if (!file) return ce_error(error,item->offset,"cannot allocate table-field-enum projection");
    bool ok = true;
    fprintf(file,"typedef enum {\n");
    for (size_t i = 0; i < col->nchoices && ok; ++i) {
        if (i > INT32_MAX) { ok = ce_error(error,item->offset,"C11 enum value must fit int"); break; }
        CeText ename = c_prefixed_case(arena,prefix,col->choices[i],upper);
        if (!ce_table_c_name(ename)) {
            ok = ce_error(error,item->offset,"enum choice %.*s does not produce a C declaration identifier",
                          (int)col->choices[i].len,col->choices[i].data);
            break;
        }
        if (!reserve_declaration(declared,ndeclared,ename,item->offset,error)) { ok = false; break; }
        if (count.len && ce_equal(count,ename)) {
            ok = ce_error(error,item->offset,"enum choice collides with count enumerator"); break;
        }
        fprintf(file,"    %.*s = %zu,\n",(int)ename.len,ename.data,i);
    }
    if (ok && count.len) {
        if (col->nchoices > INT32_MAX) ok = ce_error(error,item->offset,"C11 count enumerator must fit int");
        else ok = reserve_declaration(declared,ndeclared,count,item->offset,error);
        if (ok) fprintf(file,"    %.*s = %zu\n",(int)count.len,count.data,col->nchoices);
    }
    if (ok) fprintf(file,"} %.*s;\n",(int)type_name.len,type_name.data);
    if (fclose(file)) ok = ce_error(error,item->offset,"cannot finish table-field-enum projection");
    if (ok) {
        if (plan) {
            ce_tables_write(&bundle,plan);
            fprintf(plan,"(cesta-table-field-enum/1 %.*s %.*s %.*s (Choices",
                    (int)table->name.len,table->name.data,(int)col->name.len,col->name.data,
                    (int)type_name.len,type_name.data);
            for (size_t i = 0; i < col->nchoices; ++i) {
                CeText ename = c_prefixed_case(arena,prefix,col->choices[i],upper);
                fprintf(plan," (%.*s %.*s %zu)",(int)col->choices[i].len,col->choices[i].data,
                        (int)ename.len,ename.data,i);
            }
            fputs("))\n",plan);
        }
        if (enums) {
            record_exported_enum(enums,(ExportedEnum){
                .path=path,.table=table->name,.column=col->name,.id_column={0},
                .type_name=type_name,.prefix=prefix,.is_field_enum=true,.upper=upper
            });
        }
        *exported = type_name; *out = form(arena,"native",1); (*out)->items[1] = txt(arena,ce_text(arena,buffer,length));
    }
    free(buffer); return ok;
}

static bool emit_accessor_value(CeArena *arena, const CeColumn *col, const CeAtom *cell,
                                CeText val_prefix, bool val_upper, FILE *file, CeError *error) {
    if (col->kind == CE_COLUMN_ENUM) {
        CeText ename = c_prefixed_case(arena,val_prefix,cell->text,val_upper);
        if (!ce_table_c_name(ename))
            return ce_error(error,cell->offset,"enum accessor value is not a C declaration identifier");
        fprintf(file,"%.*s",(int)ename.len,ename.data);
        return true;
    }
    if (col->kind == CE_COLUMN_BOOL) {
        fputs(ce_is(cell->text,"true") ? "true" : "false",file);
        return true;
    }
    if (col->kind == CE_COLUMN_NAT) {
        fprintf(file,"UINT64_C(%.*s)",(int)cell->text.len,cell->text.data);
        return true;
    }
    if (col->kind == CE_COLUMN_TEXT) {
        ce_table_c_cell(cell,col,file);
        return true;
    }
    if (col->kind == CE_COLUMN_IDENTIFIER) {
        CeText ename = c_prefixed_case(arena,val_prefix,cell->text,val_upper);
        if (!ce_table_c_name(ename))
            return ce_error(error,cell->offset,"identifier accessor value is not a C declaration identifier");
        fprintf(file,"%.*s",(int)ename.len,ename.data);
        return true;
    }
    return ce_error(error,cell->offset,"unsupported accessor value column kind");
}

/* Export a total static inline lookup mapping a unique key column to a typed value column. */
static bool table_accessor_export(CeArena *arena, const char *spec, const CeAtom *item, FILE *plan,
                                  CeText **declared, size_t *ndeclared, CeText **protect, size_t *nprotect,
                                  const ExportedEnums *enums, bool *need_stdint, bool *need_stdbool,
                                  CeText *exported, CeAtom **out, CeError *error) {
    const char *path;
    if (item->len < 6 || item->items[1]->kind != CE_ATOM_TEXT || item->items[2]->kind != CE_ATOM_SYMBOL ||
        !relative_path(arena,spec,item->items[1]->text,&path))
        return ce_error(error,item->offset,"table-accessor requires FILE TABLE (fn NAME) (key COL) (column COL) (default VAL)");
    CeTables bundle;
    if (!ce_tables_load(arena,path,&bundle,error)) return false;
    const CeTable *table = ce_tables_find(&bundle,item->items[2]->text);
    if (!table) return ce_error(error,item->items[2]->offset,"table-accessor names an unknown table");

    CeText fn_name = {0}, key_type = {0}, ret_type = {0}, val_prefix = {0}, key_prefix = {0};
    size_t key_col = SIZE_MAX, val_col = SIZE_MAX;
    const CeAtom *def_val = NULL;
    bool val_upper = false, key_upper = false, has_prefix = false, has_case = false;
    bool has_key_prefix = false, has_key_case = false;
    size_t *where = ce_alloc(arena,item->len*sizeof(*where));
    const CeAtom **wvals = ce_alloc(arena,item->len*sizeof(*wvals)); size_t nwhere = 0;
    bool seen[10] = {0};
    for (size_t i = 3; i < item->len; ++i) {
        const CeAtom *a = item->items[i];
        if (head(a,"fn")) {
            if (seen[0] || a->len != 2 || a->items[1]->kind != CE_ATOM_SYMBOL || !ce_table_c_name(a->items[1]->text))
                return ce_error(error,a->offset,"table-accessor (fn NAME) requires one C declaration identifier");
            seen[0] = true; fn_name = a->items[1]->text;
        } else if (head(a,"key")) {
            if (seen[1] || a->len != 2 || a->items[1]->kind != CE_ATOM_SYMBOL)
                return ce_error(error,a->offset,"table-accessor (key COL) requires one column name");
            key_col = ce_table_column(table,a->items[1]->text);
            if (key_col == SIZE_MAX) return ce_error(error,a->offset,"table-accessor key names an unknown column");
            seen[1] = true;
        } else if (head(a,"column")) {
            if (seen[2] || a->len != 2 || a->items[1]->kind != CE_ATOM_SYMBOL)
                return ce_error(error,a->offset,"table-accessor (column COL) requires one column name");
            val_col = ce_table_column(table,a->items[1]->text);
            if (val_col == SIZE_MAX) return ce_error(error,a->offset,"table-accessor column names an unknown column");
            seen[2] = true;
        } else if (head(a,"default")) {
            if (seen[3] || a->len != 2 || a->items[1]->kind == CE_ATOM_LIST)
                return ce_error(error,a->offset,"table-accessor (default VAL) requires one scalar value");
            seen[3] = true; def_val = a->items[1];
        } else if (head(a,"key-type")) {
            if (seen[4] || a->len != 2 || a->items[1]->kind != CE_ATOM_SYMBOL || !c_identifier(a->items[1]->text))
                return ce_error(error,a->offset,"table-accessor (key-type T) requires one C type identifier");
            seen[4] = true; key_type = a->items[1]->text;
        } else if (head(a,"return")) {
            if (seen[5] || a->len != 2 || a->items[1]->kind != CE_ATOM_SYMBOL || !c_identifier(a->items[1]->text))
                return ce_error(error,a->offset,"table-accessor (return T) requires one C type identifier");
            seen[5] = true; ret_type = a->items[1]->text;
        } else if (head(a,"prefix")) {
            if (seen[6] || a->len != 2 || a->items[1]->kind != CE_ATOM_SYMBOL || !c_identifier(a->items[1]->text))
                return ce_error(error,a->offset,"table-accessor (prefix P) requires one C identifier");
            seen[6] = true; val_prefix = a->items[1]->text; has_prefix = true;
        } else if (head(a,"case")) {
            if (seen[7] || a->len != 2 || a->items[1]->kind != CE_ATOM_SYMBOL ||
                (!ce_is(a->items[1]->text,"upper") && !ce_is(a->items[1]->text,"exact")))
                return ce_error(error,a->offset,"table-accessor (case upper|exact)");
            seen[7] = true; val_upper = ce_is(a->items[1]->text,"upper"); has_case = true;
        } else if (head(a,"key-prefix")) {
            if (seen[8] || a->len != 2 || a->items[1]->kind != CE_ATOM_SYMBOL || !c_identifier(a->items[1]->text))
                return ce_error(error,a->offset,"table-accessor (key-prefix P) requires one C identifier");
            seen[8] = true; key_prefix = a->items[1]->text; has_key_prefix = true;
        } else if (head(a,"key-case")) {
            if (seen[9] || a->len != 2 || a->items[1]->kind != CE_ATOM_SYMBOL ||
                (!ce_is(a->items[1]->text,"upper") && !ce_is(a->items[1]->text,"exact")))
                return ce_error(error,a->offset,"table-accessor (key-case upper|exact)");
            seen[9] = true; key_upper = ce_is(a->items[1]->text,"upper"); has_key_case = true;
        } else if (head(a,"where")) {
            if (a->len != 3 || a->items[1]->kind != CE_ATOM_SYMBOL)
                return ce_error(error,a->offset,"filter is (where COLUMN VALUE)");
            where[nwhere] = ce_table_column(table,a->items[1]->text); wvals[nwhere] = a->items[2];
            if (where[nwhere] == SIZE_MAX || a->items[2]->kind == CE_ATOM_LIST)
                return ce_error(error,a->offset,"filter names an unknown column or nonscalar value");
            if (!ce_table_cell_type(&bundle,&table->columns[where[nwhere]],wvals[nwhere],error)) return false;
            ++nwhere;
        } else return ce_error(error,a->offset,"unknown table-accessor option");
    }
    if (!fn_name.len || key_col == SIZE_MAX || val_col == SIZE_MAX || !def_val)
        return ce_error(error,item->offset,"table-accessor requires (fn NAME) (key COL) (column COL) (default VAL)");
    if (!ce_table_cell_type(&bundle,&table->columns[val_col],def_val,error)) return false;

    /* Resolve key column (following Ref chain to target scalar column if needed). */
    const CeColumn *kcol_orig = &table->columns[key_col], *kcol = kcol_orig;
    CeText ktable_name = table->name, kcol_name = kcol_orig->name;
    for (size_t hops = 0; kcol->kind == CE_COLUMN_REF; ++hops) {
        if (hops > bundle.len) return ce_error(error,item->offset,"cyclic Ref key column");
        const CeTable *t = ce_tables_find(&bundle,kcol->target);
        size_t c = t ? ce_table_column(t,kcol->target_column) : SIZE_MAX;
        if (!t || c == SIZE_MAX) return ce_error(error,item->offset,"broken Ref key column");
        kcol = &t->columns[c]; ktable_name = t->name; kcol_name = kcol->name;
    }
    if (kcol->kind != CE_COLUMN_IDENTIFIER && kcol->kind != CE_COLUMN_NAT && kcol->kind != CE_COLUMN_ENUM)
        return ce_error(error,item->offset,"table-accessor key must be Identifier, Nat, or Enum");
    if (kcol->kind == CE_COLUMN_NAT && (has_key_prefix || has_key_case))
        return ce_error(error,item->offset,"table-accessor (key-prefix)/(key-case) apply only to Enum or Identifier keys");
    if (enums && kcol->kind != CE_COLUMN_NAT) {
        const ExportedEnum *ke = find_exported_enum(enums,path,ktable_name,kcol_name,kcol->kind == CE_COLUMN_ENUM);
        if (ke) {
            if (!key_type.len) key_type = ke->type_name;
            if (!has_key_prefix) key_prefix = ke->prefix;
            if (!has_key_case) key_upper = ke->upper;
        }
    }
    if (!key_type.len) {
        if (kcol->kind == CE_COLUMN_NAT) { key_type = ce_cstr(arena,"uint64_t"); *need_stdint = true; }
        else return ce_error(error,item->offset,"table-accessor requires (key-type T) or a prior enum export for the key column");
    } else if (ce_is(key_type,"uint64_t") || ce_is(key_type,"int64_t") || ce_is(key_type,"uint32_t") || ce_is(key_type,"int32_t")) {
        *need_stdint = true;
    }

    /* Resolve value column (following Ref chain to target scalar column if needed). */
    const CeColumn *vcol_orig = &table->columns[val_col], *vcol = vcol_orig;
    CeText vtable_name = table->name, vcol_name = vcol_orig->name;
    if (vcol_orig->kind == CE_COLUMN_REF) {
        const CeTable *t = ce_tables_find(&bundle,vcol_orig->target);
        size_t c = t ? ce_table_column(t,vcol_orig->target_column) : SIZE_MAX;
        if (!t || c == SIZE_MAX) return ce_error(error,item->offset,"broken Ref value column");
        bool found_def = false;
        for (size_t r = 0; r < t->nrows; ++r) {
            const CeAtom *cell = t->rows[r]->items[c+1];
            if (cell->kind == def_val->kind && ce_equal(cell->text,def_val->text)) { found_def = true; break; }
        }
        if (!found_def) return ce_error(error,def_val->offset,"table-accessor default does not exist in referenced table");
    }
    for (size_t hops = 0; vcol->kind == CE_COLUMN_REF; ++hops) {
        if (hops > bundle.len) return ce_error(error,item->offset,"cyclic Ref value column");
        const CeTable *t = ce_tables_find(&bundle,vcol->target);
        size_t c = t ? ce_table_column(t,vcol->target_column) : SIZE_MAX;
        if (!t || c == SIZE_MAX) return ce_error(error,item->offset,"broken Ref value column");
        vcol = &t->columns[c]; vtable_name = t->name; vcol_name = vcol->name;
    }
    if (vcol->kind != CE_COLUMN_ENUM && vcol->kind != CE_COLUMN_IDENTIFIER && (has_prefix || has_case))
        return ce_error(error,item->offset,"table-accessor (prefix)/(case) apply only to Enum or Identifier value columns");
    if (enums && (vcol->kind == CE_COLUMN_ENUM || vcol->kind == CE_COLUMN_IDENTIFIER)) {
        const ExportedEnum *ve = find_exported_enum(enums,path,vtable_name,vcol_name,vcol->kind == CE_COLUMN_ENUM);
        if (ve) {
            if (!ret_type.len) ret_type = ve->type_name;
            if (!has_prefix) val_prefix = ve->prefix;
            if (!has_case) val_upper = ve->upper;
        }
    }
    bool ret_is_cstr = false;
    if (!ret_type.len) {
        if (vcol->kind == CE_COLUMN_BOOL) { ret_type = ce_cstr(arena,"bool"); *need_stdbool = true; }
        else if (vcol->kind == CE_COLUMN_NAT) { ret_type = ce_cstr(arena,"uint64_t"); *need_stdint = true; }
        else if (vcol->kind == CE_COLUMN_TEXT) { ret_is_cstr = true; }
        else return ce_error(error,item->offset,"table-accessor requires (return T) or a prior enum export for the value column");
    } else {
        if (vcol->kind == CE_COLUMN_TEXT)
            return ce_error(error,item->offset,"table-accessor on a Text column always returns const char *");
        if (ce_is(ret_type,"bool")) *need_stdbool = true;
        if (ce_is(ret_type,"uint64_t") || ce_is(ret_type,"int64_t") || ce_is(ret_type,"uint32_t") || ce_is(ret_type,"int32_t"))
            *need_stdint = true;
    }
    if (vcol->kind == CE_COLUMN_NAT) *need_stdint = true;
    if (vcol->kind == CE_COLUMN_BOOL) *need_stdbool = true;

    /* Filter rows and check key uniqueness across selected rows. */
    CeTable selected = *table;
    selected.rows = ce_alloc(arena,(table->nrows+1)*sizeof(*selected.rows)); selected.nrows = 0;
    for (size_t r = 0; r < table->nrows; ++r) {
        bool match = true;
        for (size_t w = 0; w < nwhere; ++w) {
            const CeAtom *cell = table->rows[r]->items[where[w]+1];
            match &= cell->kind == wvals[w]->kind && ce_equal(cell->text,wvals[w]->text);
        }
        if (match) selected.rows[selected.nrows++] = table->rows[r];
    }
    CeText *rendered_keys = ce_alloc(arena,(selected.nrows+1)*sizeof(*rendered_keys));
    for (size_t r = 0; r < selected.nrows; ++r) {
        const CeAtom *kcell = selected.rows[r]->items[key_col+1];
        if (kcol->kind == CE_COLUMN_NAT) rendered_keys[r] = kcell->text;
        else {
            rendered_keys[r] = c_prefixed_case(arena,key_prefix,kcell->text,key_upper);
            if (!ce_table_c_name(rendered_keys[r]))
                return ce_error(error,kcell->offset,"table-accessor key is not a C declaration identifier");
        }
        for (size_t k = 0; k < r; ++k) {
            if (ce_equal(selected.rows[k]->items[key_col+1]->text,kcell->text) ||
                ce_equal(rendered_keys[k],rendered_keys[r]))
                return ce_error(error,kcell->offset,"table-accessor key repeats across selected rows");
        }
    }
    if (!reserve_declaration(declared,ndeclared,fn_name,item->offset,error)) return false;

    /* Pick a hygienic parameter name that cannot shadow any case/value identifier. */
    char param[64]; unsigned pord = 0; bool clash;
    do {
        if (!pord) snprintf(param,sizeof(param),"cesta_key");
        else snprintf(param,sizeof(param),"cesta_key_%u",pord);
        ++pord; clash = false;
        CeText pt = ce_cstr(arena,param);
        clash |= ce_equal(pt,fn_name) || ce_equal(pt,key_type) || (!ret_is_cstr && ce_equal(pt,ret_type));
        for (size_t r = 0; r < selected.nrows && !clash; ++r) {
            const CeAtom *vc = selected.rows[r]->items[val_col+1];
            if (kcol->kind != CE_COLUMN_NAT) clash |= ce_equal(pt,rendered_keys[r]);
            if (vcol->kind == CE_COLUMN_ENUM || vcol->kind == CE_COLUMN_IDENTIFIER)
                clash |= ce_equal(pt,c_prefixed_case(arena,val_prefix,vc->text,val_upper));
        }
        if (!clash && (vcol->kind == CE_COLUMN_ENUM || vcol->kind == CE_COLUMN_IDENTIFIER))
            clash |= ce_equal(pt,c_prefixed_case(arena,val_prefix,def_val->text,val_upper));
    } while (clash);
    if (protect && nprotect) push_unique(protect,nprotect,ce_cstr(arena,param));

    char *buffer = NULL; size_t length = 0; FILE *file = open_memstream(&buffer,&length);
    if (!file) return ce_error(error,item->offset,"cannot allocate table-accessor projection");
    bool ok = true;
    if (ret_is_cstr)
        fprintf(file,"static inline const char *%.*s(%.*s %s) {\n    switch (%s) {\n",
                (int)fn_name.len,fn_name.data,(int)key_type.len,key_type.data,param,param);
    else
        fprintf(file,"static inline %.*s %.*s(%.*s %s) {\n    switch (%s) {\n",
                (int)ret_type.len,ret_type.data,(int)fn_name.len,fn_name.data,
                (int)key_type.len,key_type.data,param,param);
    for (size_t r = 0; r < selected.nrows && ok; ++r) {
        const CeAtom *vcell = selected.rows[r]->items[val_col+1];
        fputs("    case ",file);
        if (kcol->kind == CE_COLUMN_NAT) {
            fprintf(file,"UINT64_C(%.*s)",(int)rendered_keys[r].len,rendered_keys[r].data);
            *need_stdint = true;
        } else {
            fprintf(file,"%.*s",(int)rendered_keys[r].len,rendered_keys[r].data);
        }
        fputs(": return ",file);
        ok = emit_accessor_value(arena,vcol,vcell,val_prefix,val_upper,file,error);
        if (ok) fputs(";\n",file);
    }
    if (ok) {
        fputs("    default: return ",file);
        ok = emit_accessor_value(arena,vcol,def_val,val_prefix,val_upper,file,error);
        if (ok) fputs(";\n    }\n}\n",file);
    }
    if (fclose(file)) ok = ce_error(error,item->offset,"cannot finish table-accessor projection");
    if (ok) {
        if (plan) {
            ce_tables_write(&bundle,plan);
            fprintf(plan,"(cesta-table-accessor/1 %.*s %.*s (Key %.*s) (Column %.*s) (Default ",
                    (int)fn_name.len,fn_name.data,(int)table->name.len,table->name.data,
                    (int)kcol_orig->name.len,kcol_orig->name.data,(int)vcol_orig->name.len,vcol_orig->name.data);
            ce_atom_write(def_val,plan);
            fputs(") (Rows",plan);
            for (size_t r = 0; r < selected.nrows; ++r) {
                fputs(" (",plan); ce_atom_write(selected.rows[r]->items[key_col+1],plan);
                fputc(' ',plan); ce_atom_write(selected.rows[r]->items[val_col+1],plan); fputc(')',plan);
            }
            fputs("))\n",plan);
        }
        *exported = fn_name; *out = form(arena,"native",1); (*out)->items[1] = txt(arena,ce_text(arena,buffer,length));
    }
    free(buffer); return ok;
}

bool ce_export_header(const CeGrammar *g, CeArena *arena, const char *spec, FILE *plan, CeText *out, CeError *error) {
    CeText source; CeAtom *manifest;
    if (!ce_read_file(arena,spec,&source,error) || !ce_atom_read(arena,source,&manifest,error)) return false;
    if (!head(manifest,"cesta-export/1"))
        return ce_error(error,manifest->offset,"export specification requires (cesta-export/1 ...)");
    const CeAtom *guard = NULL; bool gnu = true; Items includes = {0}, entries = {0};
    CeMacros *macros = ce_macros_new(g,NULL,error); size_t begin = 0;
    CeText *protect = NULL, *builtins = NULL, *exported = NULL;
    CeText *declared = NULL; size_t ndeclared = 0;
    ExportedEnums enums = {0};
    size_t nprotect = 0, nbuiltins = 0, nexported = 0;
    bool ok = macros != NULL, theory = false, need_stdint = false, need_stdbool = false;
    for (size_t i = 1; i < manifest->len && ok; ++i) {
        const CeAtom *item = manifest->items[i];
        if (head(item,"header")) {
            if (guard || item->len != 2 || item->items[1]->kind != CE_ATOM_SYMBOL || !c_identifier(item->items[1]->text))
                ok = ce_error(error,item->offset,"header requires one include-guard identifier");
            else guard = item->items[1];
        } else if (head(item,"profile")) {
            if (item->len != 2 || item->items[1]->kind != CE_ATOM_SYMBOL ||
                (!ce_is(item->items[1]->text,"gnu11") && !ce_is(item->items[1]->text,"c11")))
                ok = ce_error(error,item->offset,"profile is gnu11 or c11");
            else gnu = ce_is(item->items[1]->text,"gnu11");
        } else if (head(item,"include")) {
            push(&includes,(CeAtom *)item);
        } else if (head(item,"use")) {
            const char *path;
            if (theory) ok = ce_error(error,item->offset,"an export specification uses one theory");
            else if (item->len != 3 || item->items[1]->kind != CE_ATOM_TEXT || item->items[2]->kind != CE_ATOM_SYMBOL)
                ok = ce_error(error,item->offset,"use requires a module filename and theory name");
            else if (relative_path(arena,spec,item->items[1]->text,&path)) {
                begin = ce_macros_rules(macros); theory = true;
                ok = ce_macros_load(macros,path,(const char *)item->items[2]->text.data,error);
                if (!ok && !error->offset) error->offset = item->offset;
            }
        } else if (head(item,"function") || head(item,"macro")) {
            bool function = head(item,"function");
            if (!theory) { ok = ce_error(error,item->offset,"use must precede exported definitions"); break; }
            if (item->len < 3 || item->items[1]->kind != CE_ATOM_SYMBOL || item->items[2]->kind != CE_ATOM_SYMBOL ||
                !c_identifier(item->items[1]->text)) {
                ok = ce_error(error,item->offset,"export requires a C name and a constructor"); break;
            }
            CeText name = item->items[1]->text; const CeAtom *doc = NULL;
            for (size_t j = 0; j < nexported; ++j)
                if (ce_equal(exported[j],name)) { ok = ce_error(error,item->offset,"duplicate exported name"); break; }
            if (!ok) break;
            Items pairs = {0};
            for (size_t j = 3; j < item->len; ++j) {
                const CeAtom *field = item->items[j];
                if (head(field,"doc") && field->len == 2 && field->items[1]->kind == CE_ATOM_TEXT && !doc) doc = field->items[1];
                else if (field->kind == CE_ATOM_LIST && field->len == 2 && field->items[0]->kind == CE_ATOM_SYMBOL)
                    push(&pairs,(CeAtom *)field);
                else { ok = ce_error(error,field->offset,"expected (PARAMETER TYPE) or (doc TEXT)"); break; }
            }
            CeAtom *types = ce_atom_new(arena,CE_ATOM_LIST,(CeText){0},pairs.len);
            for (size_t j = 0; j < pairs.len; ++j) types->items[j] = pairs.items[j];
            free(pairs.items);
            if (!ok) break;
            CeMacroExport result = {0};
            CeMacroExportRequest request = {.name=name,.constructor=item->items[2]->text,.types=types,
                .function=function,.offset=item->offset,.plan=plan};
            ok = ce_macros_export(macros,begin,ce_macros_rules(macros),&request,arena,&result,error);
            if (!ok) break;
            exported = ce_resize(exported,nexported+1,sizeof(*exported)); exported[nexported++] = name;
            for (size_t j = 0; j < result.nprotected; ++j) push_unique(&protect,&nprotect,result.protected_names[j]);
            for (size_t j = 0; j < result.nbuiltins; ++j) push_unique(&builtins,&nbuiltins,result.builtins[j]);
            if (!reserve_declaration(&declared,&ndeclared,item->items[1]->text,item->offset,error)) { ok = false; break; }
            if (doc) {
                for (size_t j = 1; j < doc->text.len; ++j)
                    if (doc->text.data[j-1] == '*' && doc->text.data[j] == '/') { ok = ce_error(error,doc->offset,"documentation contains */"); break; }
                if (!ok) break;
                CeAtom *comment = form(arena,"native",1);
                comment->items[1] = txt(arena,printf_text(arena,"\n/* %.*s */",doc->text)); push(&entries,comment);
            }
            push(&entries,result.definition);
        } else if (head(item,"counters") || head(item,"counter-names")) {
            Table table = {0};
            if (!(ok = read_table(arena,spec,item,&table,error))) break;
            CeText name = head(item,"counters") ? table.type : table.names;
            if (!reserve_declaration(&declared,&ndeclared,name,item->offset,error)) { ok = false; break; }
            if (head(item,"counters")) {
                for (size_t r = 0; r < table.len && ok; ++r)
                    ok = reserve_declaration(&declared,&ndeclared,c_prefixed(arena,table.prefix,table.rows[r].name),item->offset,error);
                if (ok) ok = reserve_declaration(&declared,&ndeclared,c_prefixed(arena,table.prefix,table.count),item->offset,error);
                if (!ok) break;
            }
            for (size_t j = 0; j < nexported; ++j)
                if (ce_equal(exported[j],name)) { ok = ce_error(error,item->offset,"duplicate exported name"); break; }
            if (!ok) break;
            exported = ce_resize(exported,nexported+1,sizeof(*exported)); exported[nexported++] = name;
            CeAtom *block = head(item,"counters") ? table_enum(arena,&table) : table_names(arena,&table);
            if (!block) { ok = ce_error(error,item->offset,"cannot render counter table"); break; }
            if (plan) { ce_atom_write(table.generic,plan); fputc('\n',plan); }
            CeAtom *spacer = form(arena,"native",1); spacer->items[1] = txt(arena,ce_cstr(arena,""));
            push(&entries,spacer); push(&entries,block);
        } else if (head(item,"table-enum") || head(item,"table-names") || head(item,"table-rows") ||
                   head(item,"table-field-enum") || head(item,"table-accessor")) {
            CeText name = {0}; CeAtom *block = NULL;
            if (head(item,"table-field-enum"))
                ok = table_field_enum_export(arena,spec,item,plan,&declared,&ndeclared,&enums,&name,&block,error);
            else if (head(item,"table-accessor"))
                ok = table_accessor_export(arena,spec,item,plan,&declared,&ndeclared,&protect,&nprotect,&enums,&need_stdint,&need_stdbool,&name,&block,error);
            else {
                ok = table_export(arena,spec,item,plan,&declared,&ndeclared,&enums,&name,&block,error);
                need_stdint |= head(item,"table-rows");
            }
            if (!ok) break;
            for (size_t j = 0; j < nexported; ++j)
                if (ce_equal(exported[j],name)) { ok = ce_error(error,item->offset,"duplicate exported name"); break; }
            if (!ok) break;
            exported = ce_resize(exported,nexported+1,sizeof(*exported)); exported[nexported++] = name;
            push(&entries,block);
        } else ok = ce_error(error,item->offset,"unknown export specification field");
    }
    if (ok && !guard) ok = ce_error(error,manifest->offset,"export specification requires (header GUARD)");
    for (size_t i = 0; ok && i < ndeclared; ++i)
        if (ce_equal(guard->text,declared[i])) ok = ce_error(error,guard->offset,"include guard collides with a C declaration");
    if (ok && !nexported) ok = ce_error(error,manifest->offset,"export specification exports nothing");
    if (ok && !gnu && nbuiltins) ok = ce_error(error,manifest->offset,"compiler builtins require the gnu11 profile");
    if (ok) {
        /* Directives are grouped text; definitions stay structured and are
           printed by the C printer, each under its documentation. */
        char *prologue = NULL; size_t prologue_length = 0; FILE *text = open_memstream(&prologue,&prologue_length);
        if (!text) ok = ce_error(error,0,"cannot allocate export prologue");
        CeText name = guard ? guard->text : (CeText){0};
        if (ok) fprintf(text,"#ifndef %.*s\n#define %.*s 1\n",(int)name.len,name.data,(int)name.len,name.data);
        if (ok && includes.len) fputc('\n',text);
        bool has_stdint = false, has_stdbool = false;
        for (size_t i = 0; ok && i < includes.len; ++i) {
            const CeAtom *value = includes.items[i]->len == 2 ? includes.items[i]->items[1] : NULL;
            has_stdint |= value && value->kind == CE_ATOM_SYMBOL && ce_is(value->text,"<stdint.h>");
            has_stdbool |= value && value->kind == CE_ATOM_SYMBOL && ce_is(value->text,"<stdbool.h>");
            if (value && value->kind == CE_ATOM_TEXT && !memchr(value->text.data,'"',value->text.len) &&
                !memchr(value->text.data,'\\',value->text.len) && !memchr(value->text.data,'\n',value->text.len))
                fprintf(text,"#include \"%.*s\"\n",(int)value->text.len,value->text.data);
            else if (value && value->kind == CE_ATOM_SYMBOL && value->text.len > 2 && value->text.data[0] == '<' &&
                     value->text.data[value->text.len-1] == '>')
                fprintf(text,"#include %.*s\n",(int)value->text.len,value->text.data);
            else ok = ce_error(error,includes.items[i]->offset,"include requires <header> or \"header\"");
        }
        if (ok && ((need_stdint && !has_stdint) || (need_stdbool && !has_stdbool))) {
            fputc('\n',text);
            if (need_stdint && !has_stdint) fputs("#include <stdint.h>\n",text);
            if (need_stdbool && !has_stdbool) fputs("#include <stdbool.h>\n",text);
        }
        if (ok) {
            fputs("\n#if ",text);
            for (size_t i = 0; i < nexported; ++i)
                fprintf(text,"%sdefined(%.*s)",i ? " || " : "",(int)exported[i].len,exported[i].data);
            fputs("\n#error an exported name is defined as a preprocessor macro\n#endif\n",text);
        }
        if (ok && nbuiltins) {
            fputs("#if ",text);
            for (size_t i = 0; i < nbuiltins; ++i)
                fprintf(text,"%sdefined(%.*s)",i ? " || " : "",(int)builtins[i].len,builtins[i].data);
            fputs("\n#error a required compiler builtin is defined as a preprocessor macro\n#endif\n"
                  "#if !defined(__has_builtin)\n#error the compiler cannot report its builtins\n#elif ",text);
            for (size_t i = 0; i < nbuiltins; ++i)
                fprintf(text,"%s!__has_builtin(%.*s)",i ? " || " : "",(int)builtins[i].len,builtins[i].data);
            fputs("\n#error the compiler does not provide a required builtin\n#endif\n",text);
        }
        if (ok && nprotect) {
            fputs("\n/* Parameter and local names below are this header's own, whatever macros the includer defines. */\n",text);
            for (size_t i = 0; i < nprotect; ++i)
                fprintf(text,"#pragma push_macro(\"%.*s\")\n#undef %.*s\n",(int)protect[i].len,protect[i].data,
                        (int)protect[i].len,protect[i].data);
        }
        if (text) ok = fclose(text) == 0 && ok;
        Items body = {0};
        if (ok) {
            CeAtom *block = form(arena,"native",1); block->items[1] = txt(arena,ce_text(arena,prologue,prologue_length-1));
            push(&body,block);
        }
        free(prologue);
        for (size_t i = 0; ok && i < entries.len; ++i) push(&body,entries.items[i]);
        char *epilogue = NULL; size_t epilogue_length = 0; FILE *tail = ok ? open_memstream(&epilogue,&epilogue_length) : NULL;
        if (ok && !tail) ok = ce_error(error,0,"cannot allocate export epilogue");
        if (ok) {
            fputc('\n',tail);
            for (size_t i = 0; i < nprotect; ++i)
                fprintf(tail,"#pragma pop_macro(\"%.*s\")\n",(int)protect[i].len,protect[i].data);
            fprintf(tail,"%s#endif",nprotect ? "\n" : "");
            ok = fclose(tail) == 0;
            CeAtom *block = form(arena,"native",1); block->items[1] = txt(arena,ce_text(arena,epilogue,epilogue_length));
            push(&body,block);
        }
        free(epilogue);
        const char *base = strrchr(spec,'/'); base = base ? base+1 : spec;
        CeAtom *banner = form(arena,"comment",1);
        banner->items[1] = txt(arena,printf_text(arena," Generated by cesta export-header from %.*s. Edit the specification or its modules and regenerate. ",
            ce_cstr(arena,base)));
        Items unit_items = {0}; push(&unit_items,banner);
        for (size_t i = 0; i < body.len; ++i) push(&unit_items,body.items[i]);
        CeAtom *unit = list_of(arena,"unit",&unit_items); free(unit_items.items);
        CeAtom *document = form(arena,"cesta",3);
        document->items[1] = sym(arena,"native-c/1"); document->items[2] = sym(arena,"compact-c/2"); document->items[3] = unit;
        char *buffer = NULL; size_t length = 0; FILE *file = ok ? open_memstream(&buffer,&length) : NULL;
        if (ok && !file) ok = ce_error(error,0,"cannot allocate export document");
        else if (ok) {
            ce_atom_write(document,file); ok = fclose(file) == 0;
            CeNativeOutput rendered = {0};
            if (ok) ok = ce_native_text_at(g,arena,ce_text(arena,buffer,length),NULL,spec,NULL,&rendered,error);
            if (ok) *out = rendered.text;
            free(buffer);
        }
        free(body.items);
    }
    free(includes.items); free(entries.items); free(protect); free(builtins); free(exported); free(declared); free(enums.items);
    ce_macros_free(macros); return ok;
}

int ce_export_command(int argc, char **argv) {
    const char *spec = NULL, *output = NULL, *plan_path = NULL; CeError error = {{0},0};
    for (int i = 2; i < argc; ++i) {
        if (!strcmp(argv[i],"-o") && i+1 < argc) output = argv[++i];
        else if (!strcmp(argv[i],"--plan") && i+1 < argc) plan_path = argv[++i];
        else if (!spec) spec = argv[i];
        else spec = NULL, i = argc;
    }
    if (!spec || !output) { fputs("usage: cesta export-header [--plan PLAN] EXPORT-SPEC -o OUTPUT.h\n",stderr); return 1; }
    FILE *plan = NULL;
    if (plan_path && !(plan = fopen(plan_path,"w"))) { fprintf(stderr,"cesta: cannot write %s\n",plan_path); return 1; }
    CeArena arena = {0}; CeGrammar grammar = {0}; CeText text; int result = 1;
    if (ce_builtin_language(&grammar,true,&error) && ce_export_header(&grammar,&arena,spec,plan,&text,&error) &&
        write_atomically(output,text,&error)) result = 0;
    else fprintf(stderr,"%s: byte %zu: %s\n",spec,error.offset,error.message);
    if (plan && fclose(plan) && !result) { fprintf(stderr,"cesta: cannot write %s\n",plan_path); result = 1; }
    ce_grammar_free(&grammar); ce_arena_free(&arena); return result;
}
