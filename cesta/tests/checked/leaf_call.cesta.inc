
      (foreign fire flat_fire
        (params (fields (span u32 read) data) (rows (span u32 read) data)
                (guards (span u32 read) data_len) (makes (span u32 read) data_len)
                (destination (span u32 write) data) (scratch (span u32 write) data))
        (returns u64) (effects)
        (obligation "Requires valid packed selectors, readable inputs, sufficient outputs and the leaf's frame exclusions; retains no pointer."))
      (fn run (params (fields (span u32 read)) (rows (span u32 read))
                      (guards (span u32 read)) (makes (span u32 read))
                      (destination (span u32 write)) (scratch (span u32 write)))
        (returns u64) (effects)
        (body (require (le (len makes) (len destination)))
              (require (le (len makes) (len scratch)))
              (return (call fire fields rows guards makes destination scratch))))
