typedef struct Label {const char *text;} Label;
typedef struct Reader {const int *item;} Reader;
typedef struct Labels {Label items[3];} Labels;
typedef struct Owner {int *item;} Owner;
typedef struct Owners {Owner items[2];} Owners;
typedef struct Ticket {unsigned serial;} Ticket;
typedef struct Handles {const Ticket *item;} Handles;
typedef struct ReadHandle {int *item;} ReadHandle;
