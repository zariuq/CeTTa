; A call whose head is ill typed reports that error and has no non-error type.
!((+ 1 "a") 2)
!(get-type ((+ 1 "a") 2))
