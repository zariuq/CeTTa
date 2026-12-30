import!(&self, str)
import!(&self, relay, [length])

def count-words($sentence):
    length(str:split($sentence, " "))

count-words("the quick brown fox jumps over the lazy dog")
count-words("  leading   and   multiple  spaces ")
