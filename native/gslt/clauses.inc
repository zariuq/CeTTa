/* Compact heads share one ordered list of premises and endpoints. Each
 * name is a distinct rule, with its own telescope and firing witnesses. */
static bool clause_row(GsltReader *o, CeTree *row) {
    return tag(o,row,"RwPlain") || tag(o,row,"RwLet") || tag(o,row,"RwIf") ||
           tag(o,row,"EqNamed") || tag(o,row,"EqNamedIf") ||
           tag(o,row,"INamed") || tag(o,row,"INamedIf");
}

static size_t clause_count(GsltReader *o, CeTree *rows) {
    size_t total=0;
    for (size_t i=0;i<rows->len;++i) {
        CeTree *row=child(rows,i);
        total+=clause_row(o,row)?child(row,0)->len:1;
    }
    return total;
}

static const char *clause_head(GsltReader *o, CeTree *head, CeTree **params) {
    if (tag(o,head,"CDeclares") || tag(o,head,"CQuotedDeclares")) *params=child(head,1);
    else if (!tag(o,head,"CName") && !tag(o,head,"CQuoted")) {
        ce_error(o->error,head->offset,"clause needs a reading for %s",label(o,head));
        return NULL;
    }
    return name_of(o,child(head,0));
}

/* The local binding 'let a ~> b in ...' contributes one step premise.
 * Its endpoints are the source subtrees, including their scopes. */
static CeTree *step_premise(GsltReader *o, CeTree *row) {
    for (size_t i=0;i<o->grammar->nproductions;++i) {
        CeProduction *p=o->grammar->productions+i;
        if (!ce_is(p->label,"PrStep")) continue;
        CeTree *step=ce_alloc(o->arena,sizeof(*step));
        *step=(CeTree){.symbol=p->lhs,.production=(int)i,.children=&child(row,1),
                       .len=2,.offset=child(row,1)->offset};
        return step;
    }
    ce_error(o->error,row->offset,"missing step premise in the module grammar");
    return NULL;
}
