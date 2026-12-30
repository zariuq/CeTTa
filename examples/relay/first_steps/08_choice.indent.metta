import!(&self, relay, [once])

def coin():
    amb(1, 2, 5)

def make-change($target):
    if $target == 0:
        nil
    else:
        if $target < 0:
            empty()
        else:
            let $c = coin() in
                cons($c, make-change($target - $c))

# First answer
once(make-change(4))

# All answers
answers:values(collapse(make-change(4)))

# A search cut short after 2 answers
let $job = search(make-change(4)) in
    take($job, 2)
