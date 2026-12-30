# A route from 0 to 2 with a stop at 1.
include("itinerary.metta")

let $p = &trip in module:query(&m, @`rec.reverse`(zero, succ(succ(zero)), $p))
let $p = &trip in module:query(&m,
    @`rec.reverse`(succ(succ(zero)), zero, `rec.reverse`(zero, succ(succ(zero)), $p)))

# Reversing twice recovers the entire route, including every stop.
bind!(&question, @theorem(return, [a, b, `:`, Nat], [p, `:`, Route(a, b)],
    `rec.reverse`(b, a, `rec.reverse`(a, b, p)) == p))
bind!(&trial, auto(&m, ByConstructors, &question))
take(&trial, 1, 1)
bind!(&result, take(&trial, 4, 2000000))
bind!(&claim, let Page{[Proved{Definition{$T, $_}}], complete} = &result in $T)
bind!(&proof, let Page{[Proved{Definition{$_, $p}}], complete} = &result in $p)
Proof(road:check(&m, &proof, &claim))

# Make this a local law for loops at station zero.
bind!(&loops, module:install(loop:source(&program, &claim, &proof, zero)))
bind!(&home, region:open(&loops, Home, @Route(zero, zero), @[cancel]))
bind!(&twice, @fn(p, Route(zero, zero), Ref(turn, Ref(turn, p))))
bind!(&same, @Pi(p, Route(zero, zero), Id(Route(zero, zero), Ref(turn, Ref(turn, p)), p)))
Outside(road:check(&loops, @fn(p, Route(zero, zero), Refl(p)), &same))
bind!(&derived, let $t = &twice in region:derive(&loops, &home, @type:normal($t)))
let Derived{$answer, $certificate} = &derived in
    Inside($answer, Replay(road:check(&loops, $certificate, &same)))

# Send the original proof to the independently stated theorem.
bind!(&article, road:export(&m, &proof, &claim, &journey))
let $doc = &article in
    if get-metatype($doc) == Grounded:
        lean:check-ndjson(lean:theory(sealed), $doc)
    else:
        $doc
