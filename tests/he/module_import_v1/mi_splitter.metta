; A module that uses str.
!(import! &self str)
(= (parts $text) (str:split ":" $text))
