; static-import! loads a data file as SWI-PeTTa's importer does, from its
; .qlf, else its .pl, else its .metta converted to both, and its atoms join
; the space they name.  The gate runs this twice in a fresh directory: cold,
; converting the .metta, and warm, loading the .qlf that made.
!(import! &self (library lib_import))

; A plain symbol names a space, created by its first atoms; each atom counts.
!(static-import! facts fixtures/static_import_edges)
!(sort-atom (collapse (match facts (edge $x $y) ($x $y))))
!(sort-atom (collapse (get-atoms facts)))

; The atoms are static data: adding or removing an atom of their length is
; refused as the reference's static predicate refuses it; other lengths
; are free.
!(catch (add-atom facts (edge c d)))
!(catch (remove-atom facts (edge a b)))
!(catch (add-atom facts (foo x)))
!(sort-atom (collapse (match facts $p $p)))

; Importing a file again changes nothing, whichever space is named.
!(static-import! facts fixtures/static_import_edges)
!(static-import! others fixtures/static_import_edges)
!(sort-atom (collapse (match facts (edge $x $y) ($x $y))))
!(collapse (match others (edge $x $y) ($x $y)))

; Strings, numbers and nested atoms keep their values.
!(static-import! things fixtures/static_import_values)
!(collapse (match things (item $s $n $f) ($s $n $f)))
!(sort-atom (collapse (match things (pair $l $r) ($l $r))))

; A second file adds to a multifile predicate (the conversion declares
; Space/3 so); any other predicate a second file defines is redefined, and
; importing the first file again reloads it, as the reference's consult does.
!(static-import! facts fixtures/static_import_more_edges)
!(sort-atom (collapse (match facts (edge $x $y) ($x $y))))
!(static-import! triples fixtures/static_import_triples_a)
!(static-import! triples fixtures/static_import_triples_b)
!(collapse (match triples (edge $x $y $z) ($x $y $z)))
!(static-import! triples fixtures/static_import_triples_a)
!(sort-atom (collapse (match triples (edge $x $y $z) ($x $y $z))))

; A .pl file is consulted as it is, its library directives included; the
; atoms are the facts of the predicates it defines, none of a library's.
!(static-import! kb fixtures/static_import_library)
!(sort-atom (collapse (match kb (edge $x $y) ($x $y))))
!(sort-atom (collapse (get-atoms kb)))

; use-module! loads a SWI library; an unknown one raises the loader's error.
!(use-module! lists)
!(let (Error $formal $context) (catch (use-module! no_such_library)) caught)

; A file that does not exist raises the reference's existence error.
!(let (Error $formal $context) (catch (static-import! facts fixtures/no_such_file))
    caught)

; One law for every space write: an operand that names no space raises the
; term add-atom raises for it once the file is found, every atom of a static
; file being an expression ([DIFF-26]); nothing is loaded, so no space
; changes.  A missing file raises its existence error first.
!(catch (static-import! 42 fixtures/static_import_edges))
!(catch (static-import! (, facts others) fixtures/static_import_edges))
!(catch (static-import! $operand fixtures/static_import_edges))
!(case (catch (static-import! 42 fixtures/no_such_file))
   (((Error (type_error $kind $value) $context) operand-refused)
    ((Error $formal $context) file-missing)))
!(sort-atom (collapse (match facts (edge $x $y) ($x $y))))

; A seal holds against a load: a file that would drop an atom of a sealed
; head, or add one, is refused, and nothing of it is loaded.
!(import! &self seal)
!(add-atom &self (kept y))
!(seal:seal-head &self kept mine)
!(case (catch (static-import! &self fixtures/static_import_colors))
   (((Error $call (SealFault $why)) (colors $why)) ($answer (loaded $answer))))
!(seal:seal-head &self weight mine)
!(case (catch (static-import! &self fixtures/static_import_weights))
   (((Error $call (SealFault $why)) (weights $why)) ($answer (loaded $answer))))
!(collapse (match &self (kept $x) $x))
!(collapse (match &self (weight $x $y) ($x $y)))
!(catch (add-atom &self (color blue)))
!(collapse (match &self (color $x) $x))
