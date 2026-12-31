typedef struct Left { int *item; } Left;
typedef struct Right { float *item; } Right;
struct Outer { int _; union { int scalar; struct { int *promoted; }; }; };
struct Bits { unsigned flags:3; unsigned:0; unsigned other:2; };
struct Cells { Left cells[2]; };
struct Flexible { unsigned count; unsigned char data[]; };
typedef struct {int *value;} Anonymous;
typedef Left *LeftPointer;
typedef Left LeftArray[2];
typedef const Left ConstLeft;
#define FIELD(object) ((object)->item)
