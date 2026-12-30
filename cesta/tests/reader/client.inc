uint32_t drain(Reader *r) {
    uint32_t sum = 0;
    for (uint32_t i = 0; i < 8; ++i) {
        const uint8_t *p = reader_peek(r);
        if (!p) break;
        sum += *p; fence(sum);
        reader_step(r);
    }
#ifdef READER_EXTRA
    sum += reader_left(r);
#endif
    return sum + *reader_position(r);
}
int main(void) { static const uint8_t data[3] = {4,5,6}; Reader r = {data,3,0}; return drain(&r) != 15; }
