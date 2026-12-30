
    assert(spans_local_{e}() == {value});
    assert(spans_empty_{e}() == 0);
    allocations = releases = attempts = 0;
    assert(spans_heap_{e}(3) == {value});
    assert(allocations == 1 && releases == 1 && last_size == 3 * sizeof({ctype}));
    allocations = releases = attempts = 0;
    assert(spans_heap_{e}(0) == 0 && attempts == 0 && releases == 0);
    failing = 1; assert(spans_heap_{e}(3) == 0); failing = 0;
    attempts = 0; assert(spans_heap_{e}(SIZE_MAX) == 0 && attempts == 0);
    {ctype} input_{e}[2] = {{0, ({ctype}){value}}};
    {desc} empty_{e} = spans_prefix_{e}(({desc}){{NULL, 0}}, 0);
    assert(empty_{e}.data == NULL && empty_{e}.len == 0);
    {desc} p_{e} = spans_prefix_{e}(({desc}){{input_{e}, 2}}, 1);
    assert(p_{e}.data == input_{e} && p_{e}.len == 1);
