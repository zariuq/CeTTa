#ifdef READER_EXTRA
uint32_t reader_left(const Reader *r) { return r->length - r->at; }
#endif
