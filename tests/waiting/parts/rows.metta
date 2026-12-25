; Rows, and what its forms write there and on the shelf.
(row 1)
!(add-atom &self (row 2))
!(transaction (add-atom &self (row 3)))
(= (priced $x) (* 10 $x))
!(let $price (priced 4) (add-atom &self (row $price)))
!(add-atom &shelf (another))
