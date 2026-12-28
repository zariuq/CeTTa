; A function that never says return is an error of its call.
(= (nor $x) (function (seen $x)))
!(nor 5)
