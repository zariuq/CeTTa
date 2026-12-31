
int grouped(int n){switch(n){case 0:case 1:return 7;default:return 9;}}
int nested(int n,int m){switch(n){case 0:switch(m){case 1:return 3;default:return 4;}default:return 9;}}
const char *label(int n){switch(n){case 0:return "zero";default:return "other";}}
void release(int n){int *p=(int *)reserve(4);if(!p){dispose(p);return;}switch(n){case 0:dispose(p);return;default:dispose(p);return;}}
int with_break(int n){switch(n){case 0:break;default:return 9;}return 7;}
