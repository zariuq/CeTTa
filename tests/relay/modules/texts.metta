; What a text is given, and when. A file that no list names is a module by
; itself, called as the file is.
!(import! &self boxes)
!(boxes:use 1)
!(use 1)
; All of its names begin with at: , for which its importer has the prefix.
!(import! &self places)
!(places:word)
!(at:word)

; include reads a file as a part of this text: with the words of this text
; and for it, and once.
!(import-as! &self shapes sh)
!(include parts)
!(include "parts.metta")
!(nine)
!(v:here)
!(match &self (Visited utrecht) once)
; A module's file can be so divided.
!(import! &self album)
!((album:title) (album:thickness) (album:leaves))
!(leaves)

; An import that a function runs lets this program read the module. It gives
; no text a word.
(= (letters) (count (collapse (match &self (Letter $x) $x))))
(= (fetch) (import! &self letters))
!(letters)
!(fetch)
!(letters)
!(letters:first)
!(import! &self letters)
!(letters:first)
!(letters:unread)
!(letters)

; What a module declares comes before what its importer does, and what it
; imports comes before both.
!(import! &self flags)
(: mine (Definition colours::Colour (Ref flags:first)))
!(type:normal (quote (Ref mine)))

; A word names a module of the list beside the program, or else one of the
; library's. A path names a file. Modules that are called alike are two, also
; where another library brings the second.
!(import! &self depth)
!(depth:here)
!(import! &self identity)
!(identity:here)
!(import-as! &self "identity.metta" own)
!(own:here)
!(import! &self tables)
!(quote (depth:here own:here identity:cong))
!(== (quote own:here) (quote ./identity::here))

; The native part of a library comes with the file that names it.
!(import-as! &self mm0kernel mm0)
!(mm0:live)
!(import-as! &self lib_lean lean)
!(lean:theory)
