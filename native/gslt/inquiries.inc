/* Keep family inquiries as syntax with the environment at the declaration.
 * An ordinary theory and a client of an inquiry can share one parse.
 * A family can contain operations that an individual client never uses. */
static bool read_inquiries(GsltReader *o, Theory *t, CeTree *entry) {
    FamilyInquiry **end=&t->inquiries;
    for (;tag(o,entry,"MFamilyEntry");entry=child(entry,3)) {
        const char *family=name_of(o,child(entry,1));
        if (!family) return false;
        CeTree *rows=child(entry,2);
        FamilyName *env=NULL;
        for (size_t i=0;i<rows->len;++i) {
            CeTree *row=child(rows,i);
            bool ask=tag(o,row,"FAsk");
            if (ask && !ce_is(child(row,0)->spelling,"ask"))
                return ce_error(o->error,row->offset,"expected ask in family %s",family);
            const char *name=name_of(o,child(row,ask?1:0));
            if (!name) return false;
            for (FamilyName *b=env;b;b=b->prior) if (same(name,b->name))
                return ce_error(o->error,row->offset,"duplicate binding %s in family %s",name,family);
            if (ask) {
                FamilyInquiry *query=ce_alloc(o->arena,sizeof(*query));
                *query=(FamilyInquiry){.family=family,.name=name,.stage=child(row,2),
                                       .body=child(row,3),.env=env};
                *end=query;
                end=&query->next;
            }
            FamilyName *next=ce_alloc(o->arena,sizeof(*next));
            *next=(FamilyName){.name=name,.value=ask?NULL:child(row,1),.prior=env};
            env=next;
        }
    }
    return true;
}
