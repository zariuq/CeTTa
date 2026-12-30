# The middle reading is lost. Ask for it twice, then for the end marker.
import!(&self, set)
import!(&self, vectors, [Cons, Nil])
import!(&self, vmap, [vmap])

bind!(&partial, @[True, Unknown, False])
bind!(&questions, @[2, 1, 1, 0, 3, 4])
bind!(&copy, @fn(b, b))
bind!(&always, @fn(b, App(fn(x, Bool, True), b)))

set:mapped-bits(&copy, &partial, &questions)
set:mapped-bits(&always, &partial, &questions)

# With all three readings, compare a direct membership query after map.
def inspect($f):
    let* $xs = @Cons(Bool, 2, True, Cons(Bool, 1, False, Cons(Bool, 0, False, Nil(Bool)))),
         $pic = set:encode-vector(@Ref(vmap, Bool, Bool, $f, 3, $xs)) in
        Answers(map-atom(&questions, $i, set:member(set:ordinal($i), $pic)))

set:mapped-bits(&copy, @[True, False, False], &questions)
inspect(&copy)
inspect(&always)
