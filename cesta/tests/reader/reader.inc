const uint8_t *reader_peek(const Reader *r) { if (r->at < r->length) return r->bytes; return 0; }
const uint32_t *reader_position(const Reader *r) { return &r->at; }
void reader_step(Reader *r) { if (r->at < r->length) r->at += 1; fence(r->at); }
