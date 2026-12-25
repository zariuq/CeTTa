; How the lines of a file become records of the kernel: what the kernel needs is kept in its
; form, what says nothing to it is checked and left out, and anything else is not read.
!(import! &self "../../../lib/lean_check.metta")
!(import! &self "lean_kernel_writer.metta")
!(start)

; The names 1 to 3 are there, and the levels and terms with the number 0.
(= (hear $text) (kernel:hear (Record (check:as-record (json:parse $text)))))
!(answers "a name" (collapse (hear "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"u\"}}")) Stored)
!(answers "another one" (collapse (hear "{\"str\":{\"str\":\"v\",\"pre\":0},\"in\":2}")) Stored)
!(answers "a numeric component" (collapse (hear "{\"in\":3,\"num\":{\"i\":7,\"pre\":1}}")) Stored)
!(answers "a sort" (collapse (hear "{\"ie\":0,\"sort\":0}")) Stored)

(= (read-record $text) (check:as-record (json:parse $text)))
(= (reads $title $text $record) (verdict $title (== (collapse (read-record $text)) ((quote-of $record)))))
(= (quote-of $record) $record)
(= (entry-of $tag $x) (JsonObject ((JsonPair "ie" 1) (JsonPair $tag $x))))
(= (pairs-of $xs) (JsonObject $xs))

!(reads "a function without the name of its binder"
  "{\"ie\":1,\"lam\":{\"binderInfo\":\"implicit\",\"body\":0,\"name\":1,\"type\":0}}"
  (entry-of "lam" (pairs-of ((JsonPair "body" 0) (JsonPair "type" 0)))))
!(reads "a product, with its keys in another order"
  "{\"forallE\":{\"type\":0,\"name\":1,\"body\":0,\"binderInfo\":\"default\"},\"ie\":1}"
  (JsonObject ((JsonPair "forallE" (pairs-of ((JsonPair "type" 0) (JsonPair "body" 0)))) (JsonPair "ie" 1))))
!(reads "a let" "{\"ie\":1,\"letE\":{\"body\":0,\"name\":1,\"nondep\":false,\"type\":0,\"value\":0}}"
  (entry-of "letE" (pairs-of ((JsonPair "body" 0) (JsonPair "type" 0) (JsonPair "value" 0)))))
!(reads "data of another tool" "{\"ie\":1,\"mdata\":{\"data\":{\"x\":{\"ofBool\":true}},\"expr\":0}}"
  (entry-of "mdata" (pairs-of ((JsonPair "expr" 0)))))
!(reads "a numeral" "{\"ie\":1,\"natVal\":\"0123456789012345678901234567890\"}" (entry-of "natVal" 123456789012345678901234567890))
!(reads "a string" "{\"ie\":1,\"strVal\":\"ab\"}" (entry-of "strVal" (97 98)))
!(reads "the empty string" "{\"ie\":1,\"strVal\":\"\"}" (entry-of "strVal" ()))
!(reads "a string with large characters" "{\"ie\":1,\"strVal\":\"\\u00e9\\ud835\\udd38\\n\"}" (entry-of "strVal" (233 120120 10)))
!(reads "a definition without hints and the names of its block"
  "{\"def\":{\"all\":[1],\"hints\":{\"regular\":3},\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":0}}"
  (JsonObject ((JsonPair "def" (pairs-of ((JsonPair "levelParams" (JsonArray ())) (JsonPair "name" 1) (JsonPair "safety" "safe")
                                          (JsonPair "type" 0) (JsonPair "value" 0)))))))
!(reads "a theorem" "{\"thm\":{\"all\":[1],\"levelParams\":[],\"name\":1,\"type\":0,\"value\":0}}"
  (JsonObject ((JsonPair "thm" (pairs-of ((JsonPair "levelParams" (JsonArray ())) (JsonPair "name" 1) (JsonPair "type" 0) (JsonPair "value" 0)))))))
!(reads "the parameters of the quotient" "{\"quot\":{\"kind\":\"lift\",\"levelParams\":[1,2],\"name\":1,\"type\":0}}"
  (JsonObject ((JsonPair "quot" (pairs-of ((JsonPair "kind" "lift") (JsonPair "levelParams" (JsonArray (1 2))) (JsonPair "name" 1) (JsonPair "type" 0)))))))

(= (unread $title $text) (verdict $title (== (collapse (read-and-heard $text)) ())))
; Neither the driver nor the kernel has an answer for such a line, and neither fails.
(= (read-and-heard $text) (let $record (read-record $text) (kernel:hear (Record $record))))
; The driver alone has no answer.
(= (not-read $title $text) (verdict $title (== (collapse (read-record $text)) ())))
!(unread "no JSON" "{\"ie\":1,")
!(unread "a list" "[1,2]")
!(unread "a record of three things" "{\"ie\":1,\"sort\":0,\"more\":0}")
!(unread "a binder of no kind" "{\"ie\":1,\"lam\":{\"binderInfo\":\"other\",\"body\":0,\"name\":1,\"type\":0}}")
!(unread "a binder without a name" "{\"ie\":1,\"lam\":{\"binderInfo\":\"default\",\"body\":0,\"type\":0}}")
!(unread "a binder with a name that is not there" "{\"ie\":1,\"lam\":{\"binderInfo\":\"default\",\"body\":0,\"name\":99,\"type\":0}}")
!(unread "a binder with a key more" "{\"ie\":1,\"lam\":{\"a\":0,\"binderInfo\":\"default\",\"body\":0,\"name\":1,\"type\":0}}")
!(unread "a let that does not say whether it is dependent" "{\"ie\":1,\"letE\":{\"body\":0,\"name\":1,\"type\":0,\"value\":0}}")
!(unread "a let that says something else" "{\"ie\":1,\"letE\":{\"body\":0,\"name\":1,\"nondep\":0,\"type\":0,\"value\":0}}")
!(unread "a numeral that is none" "{\"ie\":1,\"natVal\":\"12a\"}")
!(unread "an empty numeral" "{\"ie\":1,\"natVal\":\"\"}")
!(unread "a numeral with a sign" "{\"ie\":1,\"natVal\":\"+1\"}")
!(unread "a numeral with a point" "{\"ie\":1,\"natVal\":\"1.0\"}")
!(unread "a negative numeral" "{\"ie\":1,\"natVal\":\"-1\"}")
!(unread "a variable far out" "{\"bvar\":1048576,\"ie\":1}")
!(unread "a component that is no string" "{\"in\":4,\"str\":{\"pre\":0,\"str\":7}}")
!(unread "a component that is a number" "{\"in\":4,\"num\":{\"i\":\"7\",\"pre\":0}}")
!(unread "data that are none" "{\"ie\":1,\"mdata\":{\"data\":0,\"expr\":0}}")
!(unread "hints that are none"
  "{\"def\":{\"all\":[1],\"hints\":\"fast\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":0}}")
!(unread "a block of names that are not there"
  "{\"thm\":{\"all\":[99],\"levelParams\":[],\"name\":1,\"type\":0,\"value\":0}}")
!(not-read "a quotient with other parameters" "{\"quot\":{\"kind\":\"type\",\"levelParams\":[2],\"name\":1,\"type\":0}}")
!(not-read "a quotient with its two parameters exchanged" "{\"quot\":{\"kind\":\"lift\",\"levelParams\":[2,1],\"name\":1,\"type\":0}}")
!(not-read "a quotient with the first parameter twice" "{\"quot\":{\"kind\":\"lift\",\"levelParams\":[1,1],\"name\":1,\"type\":0}}")
!(not-read "a quotient with the second parameter twice" "{\"quot\":{\"kind\":\"lift\",\"levelParams\":[2,2],\"name\":1,\"type\":0}}")
!(not-read "a quotient with another second parameter" "{\"quot\":{\"kind\":\"lift\",\"levelParams\":[1,3],\"name\":1,\"type\":0}}")
!(not-read "a quotient with three" "{\"quot\":{\"kind\":\"type\",\"levelParams\":[1,2,1],\"name\":1,\"type\":0}}")
; Each key of a record is asked for by its name. The other names here stand at the same place in the order of the keys.
!(unread "a let without body" "{\"ie\":1,\"letE\":{\"bodz\":0,\"name\":1,\"nondep\":false,\"type\":0,\"value\":0}}")
!(unread "a let without name" "{\"ie\":1,\"letE\":{\"body\":0,\"nama\":1,\"nondep\":false,\"type\":0,\"value\":0}}")
!(unread "a let without nondep" "{\"ie\":1,\"letE\":{\"body\":0,\"name\":1,\"none\":false,\"type\":0,\"value\":0}}")
!(unread "a let without type" "{\"ie\":1,\"letE\":{\"body\":0,\"name\":1,\"nondep\":false,\"typf\":0,\"value\":0}}")
!(unread "a let without value" "{\"ie\":1,\"letE\":{\"body\":0,\"name\":1,\"nondep\":false,\"type\":0,\"valuf\":0}}")
!(unread "data of another tool without data" "{\"ie\":1,\"mdata\":{\"date\":{},\"expr\":0}}")
!(unread "data of another tool without expr" "{\"ie\":1,\"mdata\":{\"data\":{},\"exps\":0}}")
!(unread "a definition without all" "{\"def\":{\"alm\":[1],\"hints\":\"opaque\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":0}}")
!(unread "a definition without hints" "{\"def\":{\"all\":[1],\"hint\":\"opaque\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":0}}")
!(unread "a definition without levelParams" "{\"def\":{\"all\":[1],\"hints\":\"opaque\",\"level\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":0}}")
!(unread "a definition without name" "{\"def\":{\"all\":[1],\"hints\":\"opaque\",\"levelParams\":[],\"nama\":1,\"safety\":\"safe\",\"type\":0,\"value\":0}}")
!(unread "a definition without safety" "{\"def\":{\"all\":[1],\"hints\":\"opaque\",\"levelParams\":[],\"name\":1,\"safe\":\"safe\",\"type\":0,\"value\":0}}")
!(unread "a definition without type" "{\"def\":{\"all\":[1],\"hints\":\"opaque\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"typf\":0,\"value\":0}}")
!(unread "a definition without value" "{\"def\":{\"all\":[1],\"hints\":\"opaque\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"valuf\":0}}")
!(unread "a theorem without all" "{\"thm\":{\"alm\":[1],\"levelParams\":[],\"name\":1,\"type\":0,\"value\":0}}")
!(unread "a theorem without value" "{\"thm\":{\"all\":[1],\"levelParams\":[],\"name\":1,\"type\":0,\"valuf\":0}}")
!(unread "a binder without binderInfo" "{\"ie\":1,\"lam\":{\"binder\":\"default\",\"body\":0,\"name\":1,\"type\":0}}")
!(unread "a binder without body" "{\"ie\":1,\"lam\":{\"binderInfo\":\"default\",\"bodz\":0,\"name\":1,\"type\":0}}")
!(unread "a binder without name" "{\"ie\":1,\"lam\":{\"binderInfo\":\"default\",\"body\":0,\"nama\":1,\"type\":0}}")
!(unread "a binder without type" "{\"ie\":1,\"lam\":{\"binderInfo\":\"default\",\"body\":0,\"name\":1,\"typf\":0}}")
!(unread "hints with a half" "{\"def\":{\"all\":[1],\"hints\":{\"regular\":0.5},\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":0}}")
!(unread "hints with a point" "{\"def\":{\"all\":[1],\"hints\":{\"regular\":1.0},\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":0}}")
!(unread "hints with a text" "{\"def\":{\"all\":[1],\"hints\":{\"regular\":\"1\"},\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":0}}")
!(unread "hints below zero" "{\"def\":{\"all\":[1],\"hints\":{\"regular\":-1},\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":0}}")
!(unread "hints of another kind" "{\"def\":{\"all\":[1],\"hints\":{\"irregular\":1},\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":0}}")
!(unread "hints of two kinds" "{\"def\":{\"all\":[1],\"hints\":{\"regular\":1,\"irregular\":1},\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":0}}")
!(unread "a let with a name that is not there" "{\"ie\":1,\"letE\":{\"body\":0,\"name\":99,\"nondep\":false,\"type\":0,\"value\":0}}")
!(unread "a definition in a block of names that are not there" "{\"def\":{\"all\":[99],\"hints\":\"opaque\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":0}}")
!(unread "a definition in a block with one name that is not there" "{\"def\":{\"all\":[1,99],\"hints\":\"opaque\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":0}}")
!(unread "a variable without a number" "{\"bvar\":\"0\",\"ie\":1}")
!(unread "a string that is a number" "{\"ie\":1,\"strVal\":7}")
!(unread "a numeral that is a number" "{\"ie\":1,\"natVal\":7}")
!(answers "the version of the format" (collapse (check:version (json:parse "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}"))) "3.1.0")
!(answers "two versions" (collapse (check:version (json:parse "{\"meta\":{\"format\":{\"version\":\"3.1.0\",\"version\":\"9.9.9\"}}}"))) "3.1.0")
!(answers "a name, spelled out" (collapse (check:spelled (kernel:at "in" 3))) ("u" 7))
!(reads "byte array input" "{\"ie\":1,\"byteArrayVal\":\"AB\"}" (entry-of "byteArrayVal" (65 66)))
!(refused "byte array payload must be text" (collapse (check:payload "byteArrayVal" 7)))
!(refused "a symbol cannot supply bytes" (collapse (check:payload "byteArrayVal" AB)))
!(refused "the metadata key is mandatory"
   (collapse (check:header (json:parse "{\"other\":{\"format\":{\"version\":\"3.1.0\"}}}"))))
!(refused "the version reader independently checks the metadata key"
   (collapse (check:version (json:parse "{\"other\":{\"format\":{\"version\":\"3.1.0\"}}}"))))
!(summary reading)
