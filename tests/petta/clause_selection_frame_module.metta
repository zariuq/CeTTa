; The record belongs to this call, including when a branch changes
; the key. Its first field determines whether to read another record.
(= (read-record (record $tag $value) $key)
   (case $tag
     ((retry (lookup-record (record fresh b) $key))
      ($other (found $other $value $key)))))

(= (lookup-record $record $key)
   (if (== (get-metatype $key) Expression)
       (let ($name $rest) (decons-atom $key) (key-head $name))
       (read-record $record $key)))
