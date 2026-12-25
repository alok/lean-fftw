/* Time variants of one generated function on a record written by `costlab images`.
 *   kbench IMAGE ROUNDS a.so b.so ...
 * Every .so defines the function. The variants run in a new random order in every round, on
 * the same zeroed arrays. Prints, per variant, the minimum, the lower quartile and the median over
 * the rounds of the time of one call, in ns. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef void (*kfn)(void *ctx, double *in, double *out, long col);
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
static int cmp(const void*a,const void*b){double x=*(double*)a,y=*(double*)b;return (x>y)-(x<y);}
int main(int c,char**v){
  int rounds=atoi(v[2]),nv=c-3; char fn[128]; long N,phase,n,cap;
  FILE*f=fopen(v[1],"r"); if(!f||fscanf(f,"%127s %ld %ld %ld %ld",fn,&N,&phase,&n,&cap)!=5)return 2;
  char*m=aligned_alloc(4096,(8*cap+8191)/4096*4096+4096); memset(m,0,8*cap+4096); uint64_t*w=(uint64_t*)(m+phase);
  for(long i=0;i<n;i++)if(fscanf(f,"%lx",&w[i])!=1)return 3;
  kfn*g=malloc(nv*sizeof*g);
  for(int i=0;i<nv;i++){void*h=dlopen(v[3+i],RTLD_NOW|RTLD_LOCAL);if(!h){fprintf(stderr,"%s\n",dlerror());return 1;}
    g[i]=(kfn)dlsym(h,fn);if(!g[i]){fprintf(stderr,"no %s\n",fn);return 1;}}
  size_t sz=(16*N+8191)/4096*4096+8192; double*in=aligned_alloc(4096,sz),*out=(double*)((char*)aligned_alloc(4096,sz+4096)+64);
  memset(in,0,sz);memset(out,0,sz);
  double*t=malloc(sizeof(double)*nv*rounds);int*ord=malloc(nv*sizeof(int));for(int i=0;i<nv;i++)ord[i]=i;
  long reps=1;for(;;){double a=now();for(long r=0;r<reps;r++)g[0](w,in,out,0);if(now()-a>12000)break;reps*=2;}
  srand(12345);
  for(int r=0;r<rounds;r++){
    for(int i=nv-1;i>0;i--){int j=rand()%(i+1),x=ord[i];ord[i]=ord[j];ord[j]=x;}
    for(int q=0;q<nv;q++){int i=ord[q]; for(int k=0;k<4;k++)g[i](w,in,out,0);
      double best=1e30;for(int k=0;k<3;k++){double a=now();for(long p=0;p<reps;p++)g[i](w,in,out,0);double d=(now()-a)/reps;if(d<best)best=d;}
      t[i*rounds+r]=best;}}
  for(int i=0;i<nv;i++){double*x=t+i*rounds;qsort(x,rounds,sizeof(double),cmp);
    printf("%s %s %.4f %.4f %.4f\n",fn,v[3+i],x[0],x[rounds/4],x[rounds/2]);}
  return 0;}
