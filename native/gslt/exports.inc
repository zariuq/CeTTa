/* An export operates on declarations already in scope. Edit only sort
 * positions. A term, bound variable or rule bearing the same spelling
 * keeps its identity. Sharing a value across a join cannot make a rename
 * on one side change the other. */
static bool sort_position(GsltReader *o, CeTree *row, size_t i) {
    if (i==0 && (tag(o,row,"TyBase") || tag(o,row,"SRow") || tag(o,row,"SCarrier") ||
                 tag(o,row,"IFamily") || tag(o,row,"SFamily") || tag(o,row,"TyApp") ||
                 tag(o,row,"TyMultiArrow") || (tag(o,row,"TyColl") && !collection_kind(name_of(o,child(row,0)),false)) ||
                 tag(o,row,"ERow") || tag(o,row,"TConstants") || tag(o,row,"RIList") ||
                 tag(o,row,"TCoercions") || tag(o,row,"TToken") || tag(o,row,"FConversion"))) return true;
    return (i==1 && (tag(o,row,"ERename") || tag(o,row,"SMany"))) ||
           (i==3 && (long_constructor(o,row) || tag(o,row,"TApplied") || tag(o,row,"TAppliedCore")));
}

static CeTree *edit_sort(GsltReader *o, CeTree *row, CeText from, CeText to, bool hidden) {
    if (strstr(label(o,row),"Poly") || tag(o,row,"CBoth") || tag(o,row,"CSorts")) {
        CeTree *parameters=child(row,1);
        for (size_t j=0;j<parameters->len;++j)
            if (ce_equal(child(parameters,j)->spelling,from)) hidden=true;
    }
    CeTree *out=row;
    for (size_t i=0;i<row->len;++i) {
        CeTree *part=child(row,i), *edited=part;
        if (sort_position(o,row,i) && ce_equal(part->spelling,from) && (!hidden || exported_name(o,part)))
            edited=export_global(o,part,to);
        else if (part->len) edited=edit_sort(o,part,from,to,hidden);
        if (edited==part) continue;
        if (out==row) {
            out=ce_alloc(o->arena,sizeof(*out));
            *out=*row;
            size_t bytes=row->len*sizeof(*row->children);
            out->children=ce_alloc(o->arena,bytes);
            memcpy(out->children,row->children,bytes);
        }
        child(out,i)=edited;
    }
    return out;
}

static bool declared_before(GsltReader *o, ModuleValue *value, size_t stop, CeText name) {
    for (size_t i=0;i<stop;++i) {
        CeTree *block=value->blocks[i];
        bool exported=tag(o,block,"BExports");
        if (!exported && !tag(o,block,"BTypes") && !tag(o,block,"BInductives")) continue;
        CeTree *rows=child(block,0);
        for (size_t j=0;j<rows->len;++j) {
            CeTree *row=child(rows,j);
            if (ce_equal(child(row,exported?row->len-1:0)->spelling,name)) return true;
        }
    }
    return false;
}

static bool apply_layer(GsltReader *, ModuleValue *, size_t);

static ModuleValue *apply_exports(GsltReader *o, ModuleValue *value, size_t start) {
    for (size_t i=start;i<value->count;++i) {
        CeTree *b=value->blocks[i];
        if (tag(o,b,"BLayer")) {
            if (!apply_layer(o,value,i)) return NULL;
            continue;
        }
        if (tag(o,b,"BReplacements")) {
            CeTree *rows=child(b,0);
            for (size_t k=0;k<rows->len;++k)
                if (!replace_one(o,value,i,child(rows,k))) return NULL;
            continue;
        }
        if (!tag(o,b,"BExports")) continue;
        CeTree *row=child(child(b,0),0);
        if (!tag(o,row,"ERename")) continue;
        CeText from=child(row,0)->spelling, to=child(row,1)->spelling;
        if (!declared_before(o,value,i,from)) {
            ce_error(o->error,row->offset,"cannot export an undeclared sort");
            return NULL;
        }
        if (ce_equal(from,to)) continue;
        if (declared_before(o,value,i,to)) {
            ce_error(o->error,row->offset,"export would identify distinct sorts");
            return NULL;
        }
        for (size_t j=0;j<i;++j) {
            CeTree *edited=edit_sort(o,value->blocks[j],from,to,false);
            value->blocks[j]=edit_index_refs(o,edited,from,to,(IndexShadow){0});
            if (!value->blocks[j]) return NULL;
        }
    }
    return value;
}
