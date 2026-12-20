:- module(files_ex, [make_directory_path/1, ensure_directory/1]).

make_directory_path(Path) :- '$host_service'(make_directory_path(Path)).
ensure_directory(File) :- file_directory_name(File, Dir), make_directory_path(Dir).
