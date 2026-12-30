atom item{apple, 3}
atom item{bread, 5}
atom item{milk, 4}

def all-items():
    [Pair($name, $price) for item{$name, $price} in &self]

def at-least-five($name, $price):
    if $price >= 5:
        Pair($name, $price)
    else:
        empty()

def expensive-items():
    [at-least-five($name, $price) for item{$name, $price} in &self]

# Ask before edits
answers:values(collapse(all-items()))

# Add a new item
add-atom(&self, @item{cheese, 7})

# Change bread's price from 5 to 6
let* $old = [$p for item{bread, $p} in &self],
     $r = remove-atom(&self, @item{bread, $old}),
     $a = add-atom(&self, @item{bread, 6}) in
    Updated(bread, $old, 6)

# Ask after edits: items costing at least 5
answers:values(collapse(expensive-items()))
