atom item{apple, 3}
atom item{bread, 5}
atom item{milk, 4}

# Ask before edits
[Pair($name, $price) for item{$name, $price} in &self]

# Add a new item
add-atom(&self, @item{cheese, 7})

# Change bread's price from 5 to 6
let* $old = match(&self, item{bread, $p}, $p),
     $r = remove-atom(&self, @item{bread, $old}),
     $a = add-atom(&self, @item{bread, 6}) in
    Updated(bread, $old, 6)

# Ask after edits: items costing at least 5
[Pair($name, $price) for item{$name, $price} in &self if $price >= 5]
