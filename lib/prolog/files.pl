/* Operations on files that older programs use. chdir/1 is a built-in. */
:- module(files, [can_open_file/2, chdir/1]).

/* can_open_file(+File, +Mode): whether the permissions allow it to open File, where Mode is read or
 * write. A file that is not there yet can be written if its folder can. */
can_open_file(File, Mode) :-
    (   Mode = read -> access_file(File, read)
    ;   Mode = write,
        ( exists_file(File) -> Place = File ; file_directory_name(File, Place) ),
        access_file(Place, write)
    ).
