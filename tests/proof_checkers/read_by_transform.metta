; This file goes in front of a test for the files of a language. Then a program of the calculus reads them, and not a parser.
; Both say the same of each file, so the answers in the test stay as they are.
!(import! &self "../../lib/checker_session.metta")
!(test (checker:use-reader "transform") true)
