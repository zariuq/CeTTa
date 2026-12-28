; The host grants one open file per --relay-fs input.
(= (fs:exists $file) (__cetta_lib_fs_exists $file))
(= (fs:read-text $file) (__cetta_lib_fs_read_text $file))
