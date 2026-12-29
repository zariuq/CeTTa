/* Walk productive paths of a deterministic token automaton. Every
 * accepting path denotes a different word. A repeated state can be
 * pumped, so its prefix is a witness but cannot close the domain. */
typedef struct {
    size_t state, edge, bytes;
    uint32_t next;
} WordPrefix;

static bool token_domain(Graph *g, const GsltToken *token) {
    if (!token->states[token->start].productive) return true;
    CeArena local={0};
    bool *active=ce_alloc(&local,token->count*sizeof(*active));
    WordPrefix *path=ce_alloc(&local,(token->count+1)*sizeof(*path));
    unsigned char *word=ce_alloc(&local,4*token->count+1);
    size_t depth=0, stop=g->remaining/2;
    bool covered=true;
    path[0].state=token->start;
    for (;;) {
        WordPrefix *p=path+depth;
        const GsltState *s=token->states+p->state;
        if (!p->edge && !p->next) {
            /* Keep work for checking the witnesses already produced. */
            if (g->remaining<=stop || p->bytes>=g->remaining-stop) {
                covered=false;
                g->limits|=LIMIT_WORK;
                break;
            }
            g->remaining-=1+p->bytes;
            if (s->accepts) {
                word[p->bytes]=0;
                intern(g,(Node){.text=quote(&g->arena,(const char *)word),.sort=token->sort});
            }
            if (active[p->state]) {
                covered=false;
                --depth;
                continue;
            }
            active[p->state]=true;
        }
        if (p->edge==s->count) {
            active[p->state]=false;
            if (!depth) break;
            --depth;
            continue;
        }
        GsltInterval e=s->edges[p->edge];
        if (!token->states[e.target].productive) { ++p->edge; continue; }
        uint32_t cp=p->next?p->next:e.first;
        /* Query strings are NUL-terminated. Never use a partial
         * enumeration to exclude the word containing that scalar. */
        if (!cp) { covered=false; ++cp; }
        if (cp>=e.last) { p->next=0; ++p->edge; }
        else p->next=cp+1;
        if (cp>e.last) continue;
        size_t n=cetta_utf8_encode(cp,word+p->bytes);
        if (!n) { covered=false; break; }
        path[++depth]=(WordPrefix){.state=e.target,.bytes=p->bytes+n};
    }
    ce_arena_free(&local);
    return covered;
}
