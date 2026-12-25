/* Time variants of one kernel with its data in the first-level cache.
 *   kbench KIND R FN ROUNDS a.so b.so ...      KIND = dit | leaf
 * Every .so defines FN. Prints, per variant, the median and the minimum over rounds of the
 * cycles of 512-bit code per call of the block, and the quartiles. The cycle is calibrated in every
 * round with chained fused operations. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <immintrin.h>
typedef void (*kfn)(void *ctx, double *in, double *out, long col);
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
static double calib(void){
  double best=1e30; for(int k=0;k<3;k++){ long n=20000; double t0=now();
  __asm__ volatile("vpxorq %%zmm0,%%zmm0,%%zmm0\n1:\n.rept 8\nvfmadd231pd %%zmm0,%%zmm0,%%zmm0\n.endr\ndec %0\njne 1b\n":"+r"(n)::"zmm0","cc");
  double d=(now()-t0)/(20000.0*32); if(d<best)best=d;} return best;}
static int cmp(const void*a,const void*b){double x=*(double*)a,y=*(double*)b;return (x>y)-(x<y);}
int main(int c,char**v){
  int leaf=!strcmp(v[1],"leaf"),R=atoi(v[2]),rounds=atoi(v[4]),nv=c-5; const char*fn=v[3];
  kfn*f=malloc(nv*sizeof*f);
  for(int i=0;i<nv;i++){void*h=dlopen(v[5+i],RTLD_NOW|RTLD_LOCAL);if(!h){fprintf(stderr,"%s\n",dlerror());return 1;}
    f[i]=(kfn)dlsym(h,fn);if(!f[i]){fprintf(stderr,"no %s in %s\n",fn,v[5+i]);return 1;}}
  int nq=96/R; if(nq<2)nq=2; long ns=8L*nq,N=ns*R; /* nq blocks */
  char*mem=aligned_alloc(4096,1<<20); memset(mem,0,1<<20);
  int64_t*ctx=(int64_t*)mem; double*in=(double*)(mem+65536+256),*out=(double*)(mem+65536+(leaf?65536+2048:256));
  if(!leaf){ctx[1]=0;ctx[2]=4096+64*20;ctx[3]=16*ns;ctx[4]=1;ctx[5]=nq;ctx[6]=16*ns*R-128*nq;}
  else{ctx[1]=16*(N/R);ctx[2]=nq;ctx[3]=128;ctx[4]=512;ctx[5]=16*4*R;ctx[6]=16*R;ctx[7]=32*R;ctx[8]=48*R;
    int64_t*g=(int64_t*)(mem+512);for(int i=0;i<nq+4;i++)g[i]=16L*8*(i%nq)*R;}
  for(long i=0;i<2*N+4096;i++){in[i]=0.5;}
  for(int i=0;i<16384/8*6&&i<7000;i++)((double*)(mem+4096))[i]=0.3;
  double*t=malloc(sizeof(double)*nv*rounds);int*ord=malloc(nv*sizeof(int));for(int i=0;i<nv;i++)ord[i]=i;
  long reps=1;for(;;){double a=now();for(long r=0;r<reps;r++)f[0](ctx,in,out,0);if(now()-a>25000)break;reps*=2;}
  srand(12345);
  for(int r=0;r<rounds;r++){
    for(int i=nv-1;i>0;i--){int j=rand()%(i+1),x=ord[i];ord[i]=ord[j];ord[j]=x;}
    double cy=calib();
    for(int q=0;q<nv;q++){int i=ord[q];
      for(long k=0;k<2*N;k++){in[k]=1e-3*(k%7);} f[i](ctx,in,out,0);
      double best=1e30;for(int k=0;k<4;k++){
        if(!leaf)for(long z=0;z<2*N;z++)out[z]=0.0;
        double a=now();for(long p=0;p<reps;p++)f[i](ctx,in,out,0);double d=(now()-a)/reps;if(d<best)best=d;}
      t[i*rounds+r]=best/cy/nq;}}
  for(int i=0;i<nv;i++){double*x=t+i*rounds;qsort(x,rounds,sizeof(double),cmp);
    printf("%s %s %.3f %.3f %.3f %.3f\n",fn,v[5+i],x[rounds/2],x[0],x[rounds/4],x[3*rounds/4]);}
  return 0;}
