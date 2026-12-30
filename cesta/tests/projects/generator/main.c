#include <stdio.h>
#ifdef SPECIAL
#error source flags leaked
#endif
int value(void);
int main(void) {
    printf("%d\n", value());
}
