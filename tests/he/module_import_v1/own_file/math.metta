; The program's own words for numbers, on top of the library of that name.
!(import! &self math)
(= (half-floor $x) (math:floor (/ $x 2.0)))
