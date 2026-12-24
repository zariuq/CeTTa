; Another module that uses str, under its longer name.
!(import! &self (library str))
(= (joined $left $right) (str:concat $left $right))
