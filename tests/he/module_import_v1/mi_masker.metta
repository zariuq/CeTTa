; A module that uses integer.
!(import! &self integer)
(= (masked $number) (integer:and $number 6))
