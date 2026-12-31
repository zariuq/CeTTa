/* A module first gets the ordinary grammar. If its clauses use the
 * language's notation, read the surrounding declarations with Cesta
 * and keep the original bytes of each rule block. The grammar for a
 * block is built only when its base and actual arguments are known. */

typedef struct WrittenBlock {
    size_t start;
    CeText body;
    bool found;
    struct WrittenBlock *next;
} WrittenBlock;

static bool written_space(unsigned char c) {
    return c==' ' || c=='\n' || c=='\r' || c=='\t' || c=='\f';
}

/* End of one string, quoted name or comment. SIZE_MAX is an unterminated
 * delimiter. A word of a guest alphabet is never decoded here. */
static size_t skip_delimited(CeText s, size_t i) {
    unsigned char *p=s.data;
    if (p[i]=='"') {
        for (++i;i<s.len;++i) {
            if (p[i]=='"') return i+1;
            if (p[i]=='\\') ++i;
        }
        return SIZE_MAX;
    }
    if (i+1>=s.len) return i;
    if (p[i]=='-' && p[i+1]=='-') {
        while (i<s.len && p[i]!='\n') ++i;
        return i;
    }
    if ((p[i]=='{' && p[i+1]=='-') || !memcmp(p+i,"«",2)) {
        const char *end=p[i]=='{'?"-}":"»";
        for (i+=2;i+1<s.len;++i) if (!memcmp(p+i,end,2)) return i+2;
        return SIZE_MAX;
    }
    return i;
}

static size_t after_trivia(CeText s, size_t i) {
    while (i<s.len) {
        if (written_space(s.data[i])) { ++i; continue; }
        if (s.data[i]!='-' && s.data[i]!='{') break;
        size_t end=skip_delimited(s,i);
        if (end==i) break;
        i=end;
    }
    return i;
}

/* Return the offset of a separator outside brackets. The bracket stack
 * belongs to the scan, so quoted semicolons and nested premises stay in
 * their clause, including a semicolon following a local hypothesis. */
static size_t written_end(CeText text, size_t i, unsigned char end, char *stack) {
    size_t depth=0;
    while (i<text.len) {
        size_t past=skip_delimited(text,i);
        if (past!=i) { i=past; continue; }
        unsigned char c=text.data[i];
        if (!depth && c==end) return i;
        if (c=='(' || c=='[' || c=='{') stack[depth++]=c=='('?')':c=='['?']':'}';
        else if (c==')' || c==']' || c=='}') {
            if (!depth || stack[--depth]!=c) return SIZE_MAX;
        }
        ++i;
    }
    return SIZE_MAX;
}

static bool clause_block(GsltReader *o, CeTree *b) {
    return tag(o,b,"BRewrites") || tag(o,b,"BEquations") || tag(o,b,"BInferences") || tag(o,b,"BLayer");
}

static void mark_blocks(GsltReader *o, CeTree *tree, WrittenBlock *pending) {
    if (clause_block(o,tree)) {
        for (WrittenBlock *b=pending;b;b=b->next) if (b->start==tree->offset) {
            b->found=true;
            tree->spelling=b->body;
            break;
        }
    } else for (size_t i=0;i<tree->len;++i) mark_blocks(o,child(tree,i),pending);
}

static bool notation_source(GsltReader *o, CeText source, CeTree **root) {
    if (!source.len || !cetta_gslt_source_text(source,o->error)) return false;
    CeText masked=ce_text(o->arena,source.data,source.len);
    char *stack=ce_alloc(o->arena,source.len);
    WrittenBlock *pending=NULL;
    for (size_t i=0;i<source.len;) {
        size_t past=skip_delimited(source,i);
        if (past==SIZE_MAX) return false;
        if (past!=i) { i=past; continue; }
        size_t first=i;
        while (i<source.len) {
            unsigned char c=source.data[i];
            if (c<128 && !(c>='a' && c<='z') && !(c>='A' && c<='Z') &&
                !(c>='0' && c<='9') && c!='_' && c!='!' && c!='?') break;
            ++i;
        }
        if (first==i) { ++i; continue; }
        CeText word={source.data+first,i-first};
        bool layer=ce_is(word,"Layer");
        if (!layer && !ce_is(word,"Equations") && !ce_is(word,"Rewrites") && !ce_is(word,"Inferences")) continue;
        size_t brace=after_trivia(source,i);
        /* A layer has a constructor declaration before its clauses.
         * Keep that declaration in the ordinary grammar. */
        if (layer) {
            if (brace>=source.len || source.data[brace]=='{') continue;
            size_t past_name=skip_delimited(source,brace);
            if (past_name==brace)
                while (past_name<source.len && !written_space(source.data[past_name]) &&
                       !strchr(".-{}();",source.data[past_name])) ++past_name;
            size_t dot=after_trivia(source,past_name);
            if (dot>=source.len || source.data[dot]!='.') continue;
            brace=written_end(source,dot+1,'{',stack);
        }
        if (brace>=source.len || source.data[brace]!='{') continue;
        size_t end=written_end(source,brace+1,'}',stack);
        if (end==SIZE_MAX) return false;
        WrittenBlock *b=ce_alloc(o->arena,sizeof(*b));
        *b=(WrittenBlock){.start=first,.body={source.data+first,end-first+1},.next=pending};
        pending=b;
        memset(masked.data+brace+1,' ',end-brace-1);
        i=end+1;
    }
    CeError test={0};
    if (!pending || !cetta_gslt_parse(o->grammar,o->arena,masked,root,&test)) return false;
    mark_blocks(o,*root,pending);
    for (WrittenBlock *b=pending;b;b=b->next) if (!b->found) return false;
    *o->error=(CeError){0};
    return true;
}

typedef struct {
    const char *word;
    size_t field;
    bool binder;
} WrittenPart;

typedef struct WrittenOp {
    Constructor *head;
    Judgment *call;
    Constructor *nil;
    const char *separator;
    WrittenPart *parts;
    size_t n, id;
    struct WrittenOp *next;
} WrittenOp;

typedef struct ClauseText {
    CeText bytes;
    size_t start;
    struct ClauseText *next;
} ClauseText;

typedef struct {
    GsltReader *reader;
    Theory signature;
    WrittenOp *forms;
    size_t count;
    CeGrammar grammar;
    CeArena temporary;
    WrittenOp **operators;
    bool *seen;
    ModuleValue *layer_base;
    Layer *layer;
    const char *category;
    size_t start;
} Notation;

static WrittenOp *new_word(Notation *w, Constructor *c, Judgment *j, size_t count) {
    CeArena *a=&w->temporary;
    WrittenOp *op=ce_alloc(a,sizeof(*op));
    *op=(WrittenOp){.head=c,.call=j,.next=w->forms,.id=++w->count,
                    .parts=ce_alloc(a,count*sizeof(*op->parts)),.n=count};
    return w->forms=op;
}

static const char *written_token(GsltReader *o, CeTree *token) {
    if (token->spelling.len && token->spelling.data[0]=='"') {
        size_t pos=0;
        CeText out;
        if (!ce_quoted_value(o->arena,token->spelling,&pos,&out,o->error) ||
            pos!=token->spelling.len || memchr(out.data,0,out.len)) return NULL;
        return (const char *)out.data;
    }
    return name_of(o,token);
}

static bool constructor_word(Notation *w, CeTree *row) {
    GsltReader *o=w->reader;
    Theory *t=&w->signature;
    if (tag(o,row,"TLists") || tag(o,row,"TListsSep")) {
        Constructor *pair=list_head(o,t,child(row,2));
        WrittenOp *op=new_word(w,pair,NULL,3);
        op->nil=list_head(o,t,child(row,3));
        op->separator=row->len==6?written_token(o,child(row,4)):"";
        const char *left=written_token(o,child(row,1)), *right=written_token(o,child(row,row->len-1));
        if (!pair || !op->nil || !left || !*left || !right || !*right || !op->separator) return false;
        op->parts[0].word=left;
        op->parts[2].word=right;
        return true;
    }
    if (tag(o,row,"TConstants")) {
        CeTree *words=child(row,1);
        for (size_t k=0;k<words->len;++k) {
            const char *name=name_of(o,child(child(words,k),0));
            Constructor *c=constructor(t,name);
            if (!c) return false;
            new_word(w,c,NULL,1)->parts[0].word=name;
        }
        return true;
    }
    bool line=line_constructor(o,row);
    if (!line && !long_constructor(o,row)) return true;
    Constructor *c=constructor(t,name_of(o,child(row,0)));
    CeTree *items=line?child(child(row,row->len-1),1):child(row,2);
    if (!c || !items->len) return true;
    WrittenPart *parts=ce_alloc(&w->temporary,items->len*sizeof(*parts));
    size_t fields=0, used=0;
    const char *separator=NULL;
    bool *seen=ce_alloc(&w->temporary,c->arity*sizeof(*seen));
    for (size_t i=0;i<items->len;++i) {
        CeTree *part=child(items,i);
        if (tag(o,part,"RISep") || tag(o,part,"SISepItem")) {
            if (separator || fields!=1 || (!c->kind && !c->wrapped)) return true;
            if (!(separator=written_token(o,child(part,0)))) return false;
            continue;
        }
        WrittenPart *piece=parts+used++;
        if (tag(o,part,"SITerminal") || tag(o,part,"RITerminal")) {
            const char *word=written_token(o,child(part,0));
            if (!word) return false;
            if (!*word) return true;
            piece->word=word;
            continue;
        }
        if (!line && !tag(o,part,"SIVariable")) return true;
        if (line && tag(o,part,"RIDelim")) return true;
        bool named=!line || tag(o,part,"RIName") || tag(o,part,"RINamed") || tag(o,part,"RIFunction");
        const char *name=named?name_of(o,child(part,0)):ce_format(o->arena,"argument:%zu",fields);
        size_t k=0;
        while (k<c->arity && !same(c->args[k].name,name)) ++k;
        if (k==c->arity) {
            for (k=0;k<c->arity && !same(c->args[k].binder,name);++k) {}
            if (k==c->arity) return true;
            *piece=(WrittenPart){.binder=true,.field=k};
        } else {
            if (seen[k]) return true;
            seen[k]=true;
            piece->field=k;
            ++fields;
        }
    }
    if (fields==c->arity) {
        WrittenOp *op=new_word(w,c,NULL,0);
        op->parts=parts;
        op->separator=separator;
        op->n=used;
    }
    return true;
}

static bool signed_parts(Notation *w, WrittenOp *op, CeTree *items, size_t *field, bool omit) {
    GsltReader *o=w->reader;
    for (size_t i=0;i<items->len;++i) {
        CeTree *part=child(items,i);
        if (tag(o,part,"JOptional")) {
            size_t keep=op->n;
            if (!signed_parts(w,op,child(part,0),field,omit)) return false;
            if (omit) op->n=keep;
            continue;
        }
        WrittenPart *piece=op->parts+op->n++;
        *piece=(WrittenPart){0};
        if (tag(o,part,"JPlace") || tag(o,part,"JNamed")) piece->field=(*field)++;
        else if (tag(o,part,"JColon")) piece->word=":";
        else if (tag(o,part,"JWord")) {
            if (!(piece->word=sign_text(o,child(part,0)))) return false;
        } else return false;
    }
    return true;
}

static bool judgment_word(Notation *w, CeTree *row) {
    GsltReader *o=w->reader;
    CeTree *items=child(row,1), *name=child(row,0);
    if (tag(o,row,"JWritten")) name=child(name,0);
    Judgment *j=judgment(&w->signature,name_of(o,name));
    if (!j || !items->len) return false;
    size_t length=items->len;
    bool optional=false;
    for (size_t i=0;i<items->len;++i) if (tag(o,child(items,i),"JOptional")) {
        optional=true;
        length+=child(child(items,i),0)->len;
    }
    if (optional) {
        size_t fields=0;
        if (!optional_ports(o,j,items,false,&fields) || fields!=j->arity) return false;
    }
    /* A call can hand all of its named ports on implicitly, or give
     * them in full. The ordinary scope pass checks the whole clause. */
    for (size_t omit=0;omit<=optional;++omit) {
        WrittenOp *op=new_word(w,NULL,j,length);
        op->n=0;
        size_t field=prefix_count(j->telescope);
        if (!signed_parts(w,op,items,&field,omit) || field!=j->arity) return false;
        bool word=false;
        for (size_t i=0;i<op->n;++i) word|=op->parts[i].word!=NULL;
        if (!word) return false;
    }
    return true;
}

static bool written_clauses(Notation *w, CeTree *b, ClauseText **clauses) {
    GsltReader *o=w->reader;
    CeText s=b->spelling;
    bool inference=tag(o,b,"BInferences");
    w->category=inference?"InferenceRow":tag(o,b,"BEquations")?"EquationRow":"RewriteRow";
    char *stack=ce_alloc(&w->temporary,s.len);
    size_t start=written_end(s,0,'{',stack);
    if (start>=s.len || s.data[start]!='{') return false;
    --s.len; /* omit the final closing brace */
    for (size_t i=after_trivia(s,start+1);i<s.len;i=after_trivia(s,i)) {
        size_t end=written_end(s,i,';',stack);
        if (end==SIZE_MAX) return ce_error(o->error,b->offset+i,"expected a complete clause");
        CeText text={s.data+i,end-i+1};
        CeTree *line=NULL;
        CeError ignored={0};
        if (inference && cetta_gslt_fragment(o->grammar,&w->temporary,text,"JudgmentNotation",&line,&ignored)) {
            if (!judgment_word(w,line))
                return ce_error(o->error,b->offset+i,"expected a notation of a declared judgment");
        } else {
            ClauseText *row=ce_alloc(&w->temporary,sizeof(*row));
            *row=(ClauseText){.bytes=text,.start=b->offset+i};
            *clauses=row;
            clauses=&row->next;
        }
        i=end+1;
    }
    return true;
}


/* Cesta keeps the productions for declarations, binders and premises.
 * Only the guest operation and signed call productions vary. A unary
 * injection has no word at all. It is inserted at a typed port, never
 * used as a recursive grammar production. */
static bool injection_word(const WrittenOp *op) {
    return op->head && op->n==1 && !op->parts[0].word && !op->parts[0].binder;
}

static void grammar_words(FILE *file, const char *word) {
    size_t i=0;
    while (word[i]) {
        if (written_space(word[i])) { ++i; continue; }
        size_t start=i++;
        if (!strchr("(){}[]",word[start]))
            while (word[i] && !written_space(word[i]) && !strchr("(){}[]",word[i])) ++i;
        fputc(' ',file);
        ce_quote(file,(CeText){(unsigned char *)word+start,i-start});
    }
}

static bool notation_grammar(Notation *w) {
    GsltReader *o=w->reader;
    char *text=NULL;
    size_t bytes=0;
    FILE *out=open_memstream(&text,&bytes);
    if (!out) return ce_error(o->error,0,"cannot open the notation grammar");
    fputs("WrittenGroup . Pattern ::= \"(\" Pattern \")\" ;\n"
          "WrittenBody . PrintedBody ::= Pattern ;\n"
          "WrittenBinder . PrintedBody ::= Ident \".\" Pattern ;\n"
          "WrittenBound . PrintedBody ::= \"(\" Ident \".\" Pattern \")\" ;\n"
          "WrittenGap . Pattern ::= \"_\" ;\n"
          "WrittenNot . JudgmentPremise ::= \"not\" JudgmentCall ;\n"
          "WrittenNo . Premise ::= \"not\" JudgmentCall ;\n",out);
    for (WrittenOp *op=w->forms;op;op=op->next) {
        if (injection_word(op)) continue;
        if (op->separator) {
            /* Keep a sequence in its own category. A separator inside
             * a nested term belongs to its inner production. */
            fprintf(out,"EmptyItems%zu . Entries%zu ::= ;\n",op->id,op->id);
            fprintf(out,"SomeItems%zu . Entries%zu ::= Members%zu ;\n",op->id,op->id,op->id);
            fprintf(out,"LastItem%zu . Members%zu ::= Pattern ;\n",op->id,op->id);
            fprintf(out,"RestItems%zu . Members%zu ::= \"...\" Ident ;\n",op->id,op->id);
            fprintf(out,"NextItem%zu . Members%zu ::= Pattern",op->id,op->id);
            grammar_words(out,op->separator);
            fprintf(out," Members%zu ;\n",op->id);
        }
        fprintf(out,"Written%zu . %s ::=",op->id,op->call?"SignedCall":"Pattern");
        for (size_t i=0;i<op->n;++i) {
            WrittenPart p=op->parts[i];
            if (p.word) grammar_words(out,p.word);
            else if (p.binder) fputs(" Ident",out);
            else if (op->separator) fprintf(out," Entries%zu",op->id);
            else if (op->head && op->head->args[p.field].levels) fputs(" PrintedBody",out);
            else fputs(" Pattern",out);
        }
        fputs(" ;\n",out);
    }
    int status=fclose(out);
    bool ok=!status && text && cetta_gslt_extended_grammar(&w->grammar,&w->temporary,text,o->error);
    free(text);
    if (!ok) return false;
    CeGrammar *g=&w->grammar;
    w->seen=ce_alloc(&w->temporary,w->signature.nterms*sizeof(*w->seen));
    WrittenOp **by_number=ce_alloc(&w->temporary,(w->count+1)*sizeof(*by_number));
    for (WrittenOp *op=w->forms;op;op=op->next) by_number[op->id]=op;
    w->operators=ce_alloc(&w->temporary,g->nproductions*sizeof(*w->operators));
    for (size_t i=0;i<g->nproductions;++i) {
        CeProduction *p=g->productions+i;
        if (i<o->grammar->nproductions) {
            if (!ce_equal(p->label,o->grammar->productions[i].label))
                return ce_error(o->error,0,"the notation changed a core production");
            if (ce_is(p->label,"PApp") || ce_is(p->label,"PAppQuoted") ||
                ce_is(p->label,"JBinary") || ce_is(p->label,"JAscribed"))
                p->internal=true;
        } else if (p->label.len>7 && !memcmp(p->label.data,"Written",7) &&
                   p->label.data[7]>='0' && p->label.data[7]<='9') {
            size_t id=strtoul((const char *)p->label.data+7,NULL,10);
            if (id<=w->count) w->operators[i]=by_number[id];
            if (!w->operators[i]) return ce_error(o->error,0,"unknown notation production");
        }
    }
    return true;
}

static WrittenOp *written_operation(Notation *w, CeTree *p) {
    return p->production<0?NULL:w->operators[p->production];
}

static bool tighter_level(Priority *from, Priority *to, bool *visited, Priority *levels) {
    if (visited[from-levels]) return false;
    visited[from-levels]=true;
    for (Tighter *e=from->out;e;e=e->next)
        if (e->to==to || tighter_level(e->to,to,visited,levels)) return true;
    return false;
}

/* A conflict needs a shared operand. Brackets or a terminal at either
 * adjoining edge close that side. Unrelated priorities permit both
 * readings, which the uniqueness check below will distinguish. */
static bool written_precedence(Notation *w, WrittenOp *outer, size_t position, WrittenOp *other) {
    Theory *t=&w->signature;
    if (!t->priorities || !other || !other->head || !same(outer->head->sort,other->head->sort)) return true;
    if (position && position+1<outer->n) return true;
    unsigned side=position?2:1;
    WrittenPart adjacent=other->parts[position?0:other->n-1];
    if (adjacent.word || adjacent.binder) return true;
    Priority *p=priority_root(t->priorities+(outer->head-t->terms));
    Priority *q=priority_root(t->priorities+(other->head-t->terms));
    if (p==q) return !p->sides || p->sides==side;
    memset(w->seen,0,t->nterms*sizeof(*w->seen));
    return !tighter_level(p,q,w->seen,t->priorities);
}

typedef struct WrittenName {
    const char *name;
    Slot slot;
    struct WrittenName *outer;
} WrittenName;

typedef struct WrittenUse {
    CeTree *variable;
    const Slot *source;
    const char *target;
    struct WrittenUse *next;
} WrittenUse;

typedef struct WrittenCollection {
    CeTree *call, *literal;
    Constructor *head;
    struct WrittenCollection *next;
} WrittenCollection;

typedef struct {
    Notation *notation;
    WrittenName *names, *inferred;
    Slot scope;
    WrittenUse *uses;
    WrittenCollection *collections;
} WrittenRow;

static const Slot *written_name(WrittenRow *r, const char *name) {
    for (WrittenName *n=r->names;n;n=n->outer) if (same(n->name,name)) return &n->slot;
    for (WrittenName *n=r->inferred;n;n=n->outer) if (same(n->name,name)) return &n->slot;
    return NULL;
}

static void bind_written(WrittenRow *r, const char *name, Slot slot) {
    WrittenName *n=ce_alloc(r->notation->reader->arena,sizeof(*n));
    *n=(WrittenName){name,slot,r->names};
    r->names=n;
}

static CeTree *written_form(GsltReader *o, CeTree *where, const char *label, CeTree *part) {
    CeTree *t=clause_form(o,where,label,1);
    if (t) child(t,0)=part;
    return t;
}

static CeTree *written_application(GsltReader *o, CeTree *where, const char *name, CeTree **args, size_t n) {
    CeTree *call=clause_form(o,where,"PCall",2);
    if (!call) return NULL;
    child(call,0)=clause_token(o,where,gslt_quoted_label(o->arena,name));
    child(call,1)=list_of(o,where,n);
    for (size_t i=0;i<n;++i) child(child(call,1),i)=written_form(o,args[i],"CArg",args[i]);
    return call;
}

static CeTree *inject_word(Notation *w, CeTree *term, const char *have, const char *need) {
    if (!have || !need || same(have,need)) return term;
    Constructor **path=NULL;
    size_t n;
    if (!injection_path(w->reader,&w->signature,have,need,&path,&n)) return NULL;
    while (n && term) term=written_application(w->reader,term,path[--n]->name,&term,1);
    return term;
}


static CeTree *read_notation(WrittenRow *, CeTree *, const char *, bool);
static bool notation_tag(Notation *w, CeTree *p, const char *label) {
    return ce_tree_label(&w->grammar,p,label);
}

/* Lower the author's delimiters and separator at the constructor's
 * own sort. List tails are terms. Collection tails name a remainder. */
static CeTree *read_sequence(WrittenRow *r, WrittenOp *op, CeTree *p, const char *expected) {
    Notation *w=r->notation;
    GsltReader *o=w->reader;
    Constructor *c=op->head, *carrier=c->wrapped?c->wrapped:c;
    if (p->len!=1 || !c->arity || (!op->nil && !carrier->kind)) return NULL;
    CeTree *entries=child(p,0), *row=entries->len?child(entries,0):NULL;
    size_t n=0;
    const char *rest=ce_format(o->arena,"RestItems%zu",op->id);
    for (CeTree *q=row;q && !notation_tag(w,q,rest);q=q->len==2?child(q,1):NULL) ++n;
    CeTree **args=ce_alloc(o->arena,n*sizeof(*args));
    const char *sort=op->nil?c->args[0].sort:carrier->element;
    for (size_t i=0;i<n;++i) {
        if (!(args[i]=read_notation(r,child(row,0),sort,false))) return NULL;
        row=row->len==2?child(row,1):NULL;
    }
    CeTree *tail=row?child(row,0):NULL, *result=NULL;
    if (op->nil) {
        if (tail) result=written_form(o,tail,"PVar",tail);
        else result=inject_word(w,written_application(o,p,op->nil->name,NULL,0),op->nil->sort,c->sort);
        while (result && n) {
            CeTree *pair[]={args[--n],result};
            result=written_application(o,p,c->name,pair,2);
        }
    } else {
        const char *form=carrier->kind==BAG?
            (tail?(n?"PBagRest":"PRestOnly"):(n?"PBag":"PEmpty")):carrier->kind==SET?
            (tail?(n?"PSetRest":"PSetRestOnly"):(n?"PSet":"PSetEmpty")):
            (tail?(n?"PVecRest":"PVecRestOnly"):(n?"PVec":"PVecEmpty"));
        CeTree *literal=clause_form(o,p,form,(n!=0)+(tail!=NULL));
        if (!literal) return NULL;
        if (n) {
            CeTree *members=child(literal,0)=list_of(o,p,n);
            for (size_t i=0;i<n;++i) child(members,i)=written_form(o,args[i],"EElem",args[i]);
        }
        if (tail) child(literal,n!=0)=tail;
        result=written_application(o,p,c->name,&literal,1);
        if (result && c->kind && tail) {
            WrittenCollection *entry=ce_alloc(o->arena,sizeof(*entry));
            *entry=(WrittenCollection){result,literal,c,r->collections};
            r->collections=entry;
        }
    }
    return result?inject_word(w,result,c->sort,expected):NULL;
}

static CeTree *read_spelling(WrittenRow *r, WrittenOp *op, CeTree *p, const char *expected) {
    Notation *w=r->notation;
    GsltReader *o=w->reader;
    Constructor *c=op->head;
    if (op->separator) return read_sequence(r,op,p,expected);
    if (!c->arity && op->n==1 && written_name(r,op->parts[0].word)) {
        const char *name=op->parts[0].word;
        CeTree *term=written_form(o,p,"PVar",clause_token(o,p,name));
        return inject_word(w,term,written_name(r,name)->sort,expected);
    }
    CeTree **args=ce_alloc(o->arena,c->arity*sizeof(*args));
    CeTree **names=ce_alloc(o->arena,c->arity*sizeof(*names));
    size_t index=0;
    for (size_t i=0;i<op->n;++i) {
        WrittenPart piece=op->parts[i];
        if (piece.word) continue;
        if (index>=p->len) return NULL;
        CeTree *here=child(p,index++);
        if (notation_tag(w,here,"WrittenBody")) here=child(here,0);
        if (piece.binder) {
            if (names[piece.field]) return NULL;
            names[piece.field]=here;
        } else {
            if (!written_precedence(w,op,i,written_operation(w,here))) return NULL;
            args[piece.field]=here;
        }
    }
    for (size_t i=0;i<c->arity;++i) {
        Slot slot=c->args[i];
        WrittenName *outer=r->names;
        Slot scope=r->scope;
        if (names[i]) {
            if (slot.levels!=1) return NULL;
            const char *key=name_of(o,names[i]);
            if (!key) return NULL;
            bind_written(r,key,(Slot){.sort=slot.domains[0]});
            r->scope.domains=ce_alloc(o->arena,(scope.levels+1)*sizeof(*scope.domains));
            for (size_t j=0;j<scope.levels;++j) r->scope.domains[j]=scope.domains[j];
            r->scope.domains[r->scope.levels++]=slot.domains[0];
        }
        args[i]=read_notation(r,args[i],slot.sort,false);
        r->scope=scope;
        r->names=outer;
        if (!args[i]) return NULL;
        if (names[i]) {
            CeTree *binder=clause_form(o,names[i],"PBinder",2);
            if (!binder) return NULL;
            child(binder,0)=names[i];
            child(binder,1)=args[i];
            args[i]=binder;
        }
    }
    return inject_word(w,written_application(o,p,c->name,args,c->arity),c->sort,expected);
}

static CeTree *read_signed_call(WrittenRow *r, WrittenOp *op, CeTree *p, bool negative) {
    Notation *w=r->notation;
    GsltReader *o=w->reader;
    Judgment *j=op->call;
    CeTree *args=list_of(o,p,p->len);
    args->len=0;
    size_t pos=0;
    for (size_t i=0;i<op->n;++i) {
        if (op->parts[i].word) continue;
        if (pos>=p->len) return NULL;
        size_t field=op->parts[i].field;
        CeTree *a=child(p,pos++);
        bool gap=notation_tag(w,a,"WrittenGap");
        if (gap!=(negative && field>=j->inputs)) return NULL;
        if (gap) continue;
        CeTree *term=read_notation(r,a,j->ports[field].sort,false);
        if (!term) return NULL;
        child(args,args->len++)=written_form(o,a,"CArg",term);
    }
    if (pos!=p->len) return NULL;
    CeTree *call=clause_form(o,p,"JApply",2);
    if (!call) return NULL;
    child(call,0)=clause_token(o,p,j->name);
    child(call,1)=args;
    return call;
}

static CeTree *written_premise(WrittenRow *r, CeTree *p, CeTree *call, bool negative) {
    GsltReader *o=r->notation->reader;
    if (!call || !tag(o,call,"JApply")) return NULL;
    CeTree *result=clause_form(o,p,negative?"PrAbsent":"PrNamedQuery",2+negative);
    if (!result) return NULL;
    if (negative) child(result,0)=clause_token(o,p,"not");
    child(result,negative)=child(call,0);
    child(result,negative+1)=child(call,1);
    return result;
}

/* A declared or locally bound spelling takes precedence over a word.
 * An undeclared variable can get its sort from its position. The
 * ordinary formation pass unifies all uses of such a variable. */
static CeTree *written_variable(WrittenRow *r, CeTree *p, const char *expected) {
    Notation *w=r->notation;
    GsltReader *o=w->reader;
    const char *name=name_of(o,child(p,0));
    if (!name) return NULL;
    for (WrittenName *n=r->names;n;n=n->outer)
        if (same(n->name,name)) return inject_word(w,p,n->slot.sort,expected);
    Constructor *c=constructor(&w->signature,name);
    if (nullary_at_source(c) && !c->arity)
        return inject_word(w,written_application(o,p,c->name,NULL,0),c->sort,expected);
    if (expected) {
        WrittenName *n=r->inferred;
        while (n && !same(n->name,name)) n=n->outer;
        if (!n) {
            n=ce_alloc(o->arena,sizeof(*n));
            *n=(WrittenName){name,r->scope,r->inferred};
            n->slot.sort=expected;
            r->inferred=n;
        } else if (!same(n->slot.sort,expected)) {
            size_t length;
            if (injection_path(o,&w->signature,expected,n->slot.sort,NULL,&length))
                n->slot.sort=expected;
        }
        WrittenUse *site=ce_alloc(o->arena,sizeof(*site));
        *site=(WrittenUse){p,&n->slot,expected,r->uses};
        r->uses=site;
    }
    return p;
}

/* A later argument may determine a narrower sort for a variable.
 * Insert each silent constructor at its own occurrence only after
 * seeing all uses, including those in a conclusion. */
static bool insert_injections(WrittenRow *r) {
    for (WrittenUse *u=r->uses;u;u=u->next) {
        if (same(u->source->sort,u->target)) continue;
        CeTree *inner=ce_alloc(r->notation->reader->arena,sizeof(*inner));
        *inner=*u->variable;
        CeTree *term=inject_word(r->notation,inner,u->source->sort,u->target);
        if (!term) return false;
        *u->variable=*term;
    }
    return true;
}

/* Preserve the collection reading of a written context rule. A named
 * application fixes its own carrier. A printed member context with
 * one eligible carrier also applies to the structural collection. */
static void collection_reading(WrittenRow *r, CeTree *row) {
    GsltReader *o=r->notation->reader;
    if (!r->collections || !tag(o,row,"RwIf")) return;
    CeTree *ps=child(row,1);
    if (ps->len!=1 || !tag(o,child(ps,0),"PrStep")) return;
    CeTree *step=child(ps,0);
    if (!tag(o,child(step,0),"PVar") || !tag(o,child(step,1),"PVar")) return;
    WrittenCollection *a=r->collections, *b=a;
    while (a && a->call!=child(row,row->len-2)) a=a->next;
    while (b && b->call!=child(row,row->len-1)) b=b->next;
    if (!a || !b || a->head!=b->head) return;
    Theory *t=&r->notation->signature;
    if (!literal_carrier(t,a->head)) return;
    for (size_t i=0;i<t->nterms;++i)
        if (t->terms+i!=a->head && t->terms[i].kind==a->head->kind && literal_carrier(t,t->terms+i)) return;
    child(row,row->len-2)=a->literal;
    child(row,row->len-1)=b->literal;
}

static const char *argument_sort(WrittenRow *r, CeTree *p) {
    GsltReader *o=r->notation->reader;
    if (tag(o,p,"PVar")) {
        const Slot *s=written_name(r,name_of(o,child(p,0)));
        if (s) return s->sort;
    } else if (call_pattern(o,p)) {
        Constructor *c=constructor(&r->notation->signature,name_of(o,child(p,0)));
        if (c) return c->sort;
    }
    return NULL;
}

static CeTree *written_args(WrittenRow *r, CeTree *p, const char *expected, bool negative) {
    Notation *w=r->notation;
    GsltReader *o=w->reader;
    bool formal=tag(o,p,"PApplyFormal");
    bool call=tag(o,p,"JApply") || tag(o,p,"PrNamedQuery") || tag(o,p,"PrQuery") || tag(o,p,"PrAbsent");
    const char *name=name_of(o,child(p,call?p->len-2:0));
    if (!name) return NULL;
    Judgment *j=call?judgment(&w->signature,name):NULL;
    Constructor *c=call || formal?NULL:constructor(&w->signature,name);
    if (!call && !formal && !c) return NULL;
    CeTree *args=p->len>1?child(p,p->len-1):NULL;
    size_t n=args?args->len:0;
    size_t hidden=prefix_count(j?j->telescope:c?c->telescope:NULL);
    if (j && n+hidden!=(negative?j->inputs:j->arity)) return NULL;
    if (c && n+hidden!=c->arity) return NULL;
    const Slot *function=formal?written_name(r,name):NULL;
    const char **sorts=formal && !function?ce_alloc(o->arena,n*sizeof(*sorts)):NULL;
    for (size_t i=0;i<n;++i) {
        CeTree *arg=child(args,i);
        const char *sort=j?j->ports[hidden+i].sort:c?c->args[hidden+i].sort:
                         function && i<function->levels?function->domains[i]:NULL;
        if (!(child(arg,0)=read_notation(r,child(arg,0),sort,false))) return NULL;
        if (sorts) sorts[i]=argument_sort(r,child(arg,0));
    }
    if (sorts && expected) {
        WrittenName *v=ce_alloc(o->arena,sizeof(*v));
        *v=(WrittenName){name,{.sort=expected,.levels=n,.domains=sorts},r->inferred};
        r->inferred=v;
    }
    return c?inject_word(w,p,c->sort,expected):p;
}

static CeTree *read_notation(WrittenRow *r, CeTree *p, const char *expected, bool negative) {
    Notation *w=r->notation;
    GsltReader *o=w->reader;
    if (!p) return NULL;
    if (p->production==-1) return p;
    WrittenOp *op=written_operation(w,p);
    if (op) return op->call?read_signed_call(r,op,p,negative):read_spelling(r,op,p,expected);
    if (notation_tag(w,p,"WrittenGroup") && expected) {
        /* In a list position with declared parentheses, (x) is a
         * singleton list. Parentheses at a different sort still group. */
        for (WrittenOp *q=w->forms;q;q=q->next)
            if (q->nil && same(expected,q->head->sort) &&
                same(q->parts[0].word,"(") && same(q->parts[2].word,")")) return NULL;
    }
    if (notation_tag(w,p,"WrittenGroup") || notation_tag(w,p,"JSigned"))
        return read_notation(r,child(p,0),expected,negative);
    if (notation_tag(w,p,"WrittenBinder") || notation_tag(w,p,"WrittenBound")) {
        const char *key=name_of(o,child(p,0));
        if (!key) return NULL;
        WrittenName *outer=r->names;
        bind_written(r,key,(Slot){0});
        CeTree *body=read_notation(r,child(p,1),expected,false);
        r->names=outer;
        CeTree *result=clause_form(o,p,"PBinder",2);
        if (!body || !result) return NULL;
        child(result,0)=child(p,0);
        child(result,1)=body;
        return result;
    }
    if (notation_tag(w,p,"WrittenNot") || notation_tag(w,p,"WrittenNo")) {
        CeTree *call=read_notation(r,child(p,0),NULL,true);
        if (!call) return NULL;
        if (notation_tag(w,p,"WrittenNo")) return written_premise(r,p,call,true);
        CeTree *q=clause_form(o,p,"JPAbsent",2);
        if (!q) return NULL;
        child(q,0)=clause_token(o,p,"not");
        child(q,1)=call;
        return q;
    }
    if (notation_tag(w,p,"PrSigned") || notation_tag(w,p,"PrAbsentSigned")) {
        bool absent=p->len==2;
        if (absent && !ce_is(child(p,0)->spelling,"not")) return NULL;
        return written_premise(r,p,read_notation(r,child(p,absent),NULL,absent),absent);
    }
    if (p->production>=(int)o->grammar->nproductions) return NULL;
    if (tag(o,p,"PVar")) return written_variable(r,p,expected);
    if (tag(o,p,"PApplyFormal") || tag(o,p,"PCall") || tag(o,p,"PInstance") ||
        tag(o,p,"PConst") || tag(o,p,"JApply") || tag(o,p,"PrQuery") ||
        tag(o,p,"PrNamedQuery") || tag(o,p,"PrAbsent"))
        return written_args(r,p,expected,negative || tag(o,p,"PrAbsent"));
    if (expected && collection_pattern(o,p).kind && !sort_carrier(&w->signature,expected)) return NULL;
    if (tag(o,p,"CBinding") || tag(o,p,"CDeclared")) {
        Slot slot={0};
        if (!slot_profile(o,&w->signature,child(p,1),NULL,&slot)) return NULL;
        bind_written(r,name_of(o,child(p,0)),slot);
        return p;
    }
    if (tag(o,p,"JPAbsent") && !ce_is(child(p,0)->spelling,"not")) return NULL;
    bool introduced=tag(o,p,"JPFresh") || tag(o,p,"JPFreshWith");
    WrittenName *outer=r->names;
    if (introduced) {
        Slot slot={0};
        if (!slot_profile(o,&w->signature,child(p,2),NULL,&slot)) return NULL;
        bind_written(r,name_of(o,child(p,1)),slot);
    } else if (tag(o,p,"PBinder")) {
        bind_written(r,name_of(o,child(p,0)),(Slot){0});
        introduced=true;
    } else if (tag(o,p,"PMulti")) {
        CeTree *names=child(p,0);
        for (size_t i=0;i<names->len;++i) bind_written(r,name_of(o,child(names,i)),(Slot){0});
        introduced=true;
    }
    for (size_t i=0;i<p->len;++i) {
        CeTree *part=read_notation(r,child(p,i),NULL,tag(o,p,"JPAbsent"));
        if (!part) return NULL;
        child(p,i)=part;
    }
    if (introduced) r->names=outer;
    return p;
}


static CeTree *copy_reading(CeArena *a, CeTree *p, size_t start) {
    CeTree *copy=ce_alloc(a,sizeof(*copy));
    *copy=*p;
    copy->offset+=start;
    if (p->spelling.len) copy->spelling=ce_text(a,p->spelling.data,p->spelling.len);
    if (p->len) copy->children=ce_alloc(a,p->len*sizeof(*p->children));
    for (size_t i=0;i<p->len;++i) child(copy,i)=copy_reading(a,child(p,i),start);
    return copy;
}

typedef struct {
    CeForest forest;
    CeTokens tokens;
    int *pending;
    size_t *visited, epoch;
    CeTree *answer;
    bool ambiguous;
} WrittenForest;

/* Discard a split if no reading of its adjacent operand has the
 * required precedence. Keep the operand itself intact, since other
 * parents of the same span can need it. This avoids visiting all
 * bracketings of a long associative chain to discover one reading. */
static bool compatible_split(Notation *w, const CeForest *forest, CeForestNode *n, CePacked alt) {
    if (n->kind!=CE_FOREST_PREFIX || alt.right<0) return true;
    WrittenOp *op=w->operators[n->production];
    if (!op || !op->head || (n->dot!=1 && n->dot!=w->grammar.productions[n->production].len)) return true;
    CeForestNode *part=forest->nodes+alt.right;
    if (!part->len) return true;
    size_t position=n->dot==1?0:op->n-1;
    for (size_t j=0;j<part->len;++j) {
        WrittenOp *other=w->operators[part->alternatives[j].production];
        if (written_precedence(w,op,position,other)) return true;
    }
    return false;
}

static bool priority_filter(Notation *w, CeForest *forest, CeArena *a) {
    if (!w->signature.priorities || ce_forest_count(forest,2)==1) return true;
    bool *dead=ce_alloc(a,forest->len*sizeof(*dead)), changed;
    do {
        changed=false;
        for (size_t i=0;i<forest->len;++i) {
            CeForestNode *n=forest->nodes+i;
            if (!n->len) continue;
            size_t keep=0;
            for (size_t j=0;j<n->len;++j) {
                CePacked p=n->alternatives[j];
                if ((p.left>=0 && dead[p.left]) || (p.right>=0 && dead[p.right]) ||
                    !compatible_split(w,forest,n,p)) continue;
                n->alternatives[keep++]=p;
            }
            if (keep!=n->len) {
                n->len=keep;
                dead[i]=!keep;
                changed=true;
            }
        }
    } while (changed && !dead[forest->root]);
    return !dead[forest->root];
}

/* Select alternatives only at nodes used by this reading. A choice is
 * restored before the surrounding packed forest is inspected again. */
static int written_choice(WrittenForest *f) {
    size_t n=1;
    f->pending[0]=f->forest.root;
    ++f->epoch;
    while (n) {
        int id=f->pending[--n];
        if (f->visited[id]==f->epoch) continue;
        f->visited[id]=f->epoch;
        CeForestNode *node=f->forest.nodes+id;
        if (node->len>1) return id;
        if (!node->len) continue;
        CePacked alt=node->alternatives[0];
        if (alt.left>=0) f->pending[n++]=alt.left;
        if (alt.right>=0) f->pending[n++]=alt.right;
    }
    return -1;
}

/* A charge reuses the guest rule's parameters. Carry their declared
 * sorts into the reading of the charge before inserting coercions. */
static bool charge_scope(WrittenRow *r, CeTree *row) {
    Notation *w=r->notation;
    GsltReader *o=w->reader;
    LayerRow charge={0};
    Slot held={0};
    if (!layer_clause(o,row,&charge) || !slot_profile(o,&w->signature,w->layer->resource,NULL,&held)) return false;
    bind_written(r,w->layer->held,held);
    for (size_t i=0;i<w->layer_base->count;++i) {
        CeTree *b=w->layer_base->blocks[i];
        if (!tag(o,b,"BRewrites")) continue;
        CeTree *rows=child(b,0);
        for (size_t k=0;k<rows->len;++k) {
            LayerRow original={0};
            if (!layer_clause(o,child(rows,k),&original) || !same(original.name,charge.name)) continue;
            CeTree *xs=original.bindings;
            for (size_t j=0;xs && j<xs->len;++j) {
                Slot slot={0};
                CeTree *field=child(xs,j);
                if (!slot_profile(o,&w->signature,child(field,1),NULL,&slot)) return false;
                bind_written(r,name_of(o,child(field,0)),slot);
            }
            return true;
        }
    }
    return false;
}

static void selected_reading(Notation *w, WrittenForest *f) {
    CeArena trial={0};
    CeError ignored={0};
    CeTree *row=NULL;
    if (ce_tree_from_forest(&w->grammar,&f->forest,&f->tokens,&trial,&row,&ignored)) {
        GsltReader view=*w->reader;
        view.arena=&trial;
        view.error=&ignored;
        Notation one=*w;
        one.reader=&view;
        WrittenRow r={.notation=&one};
        CeTree *term=!w->layer || charge_scope(&r,row)?read_notation(&r,row,NULL,false):NULL;
        if (term && insert_injections(&r) && !ignored.message[0]) {
            collection_reading(&r,term);
            if (!f->answer) f->answer=copy_reading(w->reader->arena,term,w->start);
            else if (!ce_tree_equal(w->reader->grammar,f->answer,term)) f->ambiguous=true;
        }
    }
    ce_arena_free(&trial);
}

static CeTree *written_clause(Notation *w, ClauseText *row) {
    GsltReader *o=w->reader;
    WrittenForest f={.forest={.root=-1}};
    CeError guest={0};
    w->start=row->start;
    if (cetta_gslt_clause_forest(&w->grammar,row->bytes,w->category,&f.tokens,&f.forest,&guest)) {
        typedef struct { CeForestNode *node; CePacked *choices; size_t count, next; } Choice;
        CeArena search={0};
        size_t n=f.forest.len;
        Choice *stack=ce_alloc(&search,n*sizeof(*stack));
        f.pending=ce_alloc(&search,(n+1)*sizeof(*f.pending));
        f.visited=ce_alloc(&search,n*sizeof(*f.visited));
        size_t depth=0;
        if (priority_filter(w,&f.forest,&search)) for (;;) {
            int id=written_choice(&f);
            if (id>=0) {
                CeForestNode *node=f.forest.nodes+id;
                stack[depth++]=(Choice){node,node->alternatives,node->len,1};
                node->len=1;
                continue;
            }
            selected_reading(w,&f);
            while (depth) {
                Choice *c=stack+depth-1;
                if (!f.ambiguous && c->next<c->count) {
                    c->node->alternatives=c->choices+c->next++;
                    break;
                }
                c->node->alternatives=c->choices;
                c->node->len=c->count;
                --depth;
            }
            if (!depth) break;
        }
        ce_arena_free(&search);
    }
    ce_forest_free(&f.forest);
    ce_tokens_free(&f.tokens);
    if (f.ambiguous) {
        ce_error(o->error,row->start,"a clause has two readings in the declared notation");
        return NULL;
    }
    if (f.answer) {
        if (tag(o,f.answer,"IBare") || tag(o,f.answer,"IBareIf")) {
            size_t end=row->bytes.len-1;
            while (end && written_space(row->bytes.data[end-1])) --end;
            f.answer->spelling=ce_text(o->arena,row->bytes.data,end);
        }
        return f.answer;
    }
    /* A single rule can always be written with the explicit constructors
     * of the module grammar. The choice is made for the whole clause. */
    CeError error={0};
    CeTree *plain=NULL;
    if (cetta_gslt_fragment(o->grammar,&w->temporary,row->bytes,w->category,&plain,&error))
        return copy_reading(o->arena,plain,row->start);
    CeError *why=guest.offset>error.offset?&guest:&error;
    ce_error(o->error,row->start+why->offset,"cannot read clause in the declared notation (%s)",why->message);
    return NULL;
}

static bool notation_block(Notation *w, ModuleValue *v, size_t at) {
    GsltReader *o=w->reader;
    ModuleValue prefix=*v;
    prefix.count=at;
    if (!read_signature(o,&w->signature,&prefix) || !judgment_signatures(o,&w->signature,&prefix)) return false;
    for (size_t i=0;i<at;++i) {
        CeTree *block=v->blocks[i];
        if (tag(o,block,"BJudgments")) {
            CeTree *rows=child(block,0);
            for (size_t j=0;j<rows->len;++j)
                if (tag(o,child(rows,j),"JWritten") && !judgment_word(w,child(rows,j))) return false;
        }
        if (!tag(o,block,"BTerms")) continue;
        CeTree *terms=child(block,0);
        for (size_t j=0;j<terms->len;++j)
            if (!constructor_word(w,child(terms,j))) return false;
    }
    CeTree *block=v->blocks[at];
    Layer layer={.o=o,.at=block,.base=w->signature};
    if (tag(o,block,"BLayer")) {
        if (!layer_head(&layer)) return ce_error(o->error,block->offset,"invalid layer declaration");
        w->layer=&layer;
        w->layer_base=&prefix;
    }
    ClauseText *clauses=NULL;
    if (!written_clauses(w,block,&clauses) || !notation_grammar(w)) return false;
    size_t n=0;
    for (ClauseText *text=clauses;text;text=text->next) ++n;
    CeTree *rows=list_of(o,block,n);
    size_t k=0;
    for (ClauseText *text=clauses;text;text=text->next)
        if (!(child(rows,k++)=written_clause(w,text))) return false;
    CeTree *result=clause_form(o,block,label(o,block),block->len);
    if (!result) return false;
    for (size_t j=0;j+1<block->len;++j) child(result,j)=child(block,j);
    child(result,block->len-1)=rows;
    v->blocks[at]=result;
    return true;
}

static bool read_written_blocks(GsltReader *o, ModuleValue *v, size_t first) {
    for (size_t i=first;i<v->count;++i) {
        CeTree *block=v->blocks[i];
        if (!block->spelling.len || !clause_block(o,block)) continue;
        Notation w={.reader=o};
        bool ok=notation_block(&w,v,i);
        ce_grammar_free(&w.grammar);
        ce_arena_free(&w.temporary);
        if (!ok) return false;
    }
    return true;
}
