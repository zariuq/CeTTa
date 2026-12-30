import!(&self, str)
import!(&self, relay, [filter, length])

def count-words($sentence):
    length(filter(fn(w, not(w == "")), str:split(" ", $sentence)))

count-words("the quick brown fox jumps over the lazy dog")
count-words("  leading   and   multiple  spaces ")
count-words("")
