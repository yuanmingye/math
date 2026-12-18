// Propose a binary subdivision and per-axis panels for the rational kernel
// checker in Inaba13/ConeCheck.lean. Approximate arithmetic only selects
// candidates. Neither this program nor its rounding is trusted by Lean.
#include <bits/stdc++.h>
using namespace std;
constexpr int D=16384, N=1000000;
constexpr double e=1./(D*1.L*D*D),re=79./75.;
struct Tile{
 int a,b,l,h;
};
struct Pair{
 double x,y;
 Pair rot(){return {(x+3*y)/2,(y-x)/2};}
 double dot(double t){return x+y*t;}
};
struct Panel{
 int a,b,k,m,w;
 long long charge()const{return 1LL*(b-a)*w;}
};
struct Row:vector<Panel>{
 long long score=0;
};
struct Wedge{
 double L,H,Q,R,W,X,Y,Z;
 Pair p,q;
 Wedge(Tile v,int n){
   double a=1.*v.a/D,b=1.*v.b/D,l=1.*v.l/D,h=1.*v.h/D;
   p={1,l};q={1,h}; for(int i=0;i<n;i++)p=p.rot(),q=q.rot();
   auto minmax=[&](double x,double y){return min({x*a,x*b,y*a,y*b});};
   X=minmax(p.x,q.x);W=-minmax(-p.x,-q.x);Y=minmax(p.y,q.y);Z=-minmax(-p.y,-q.y);
   L=a*(1+3*l*l)-3./(D*D); H=b*(1+3*h*h)+2./(D*D);
   Q=a*a*(1+3*l*l)-3*e;R=b*b*(1+3*h*h)+2*e;
 }
 Panel val(int a,int b){
   double l=1.*a/D,h=1.*b/D;
   double lo=min({p.dot(l),p.dot(h),q.dot(l),q.dot(h)}),hi=max({p.dot(l),p.dot(h),q.dot(l),q.dot(h)});
   double z=max(l*l,h*h),u=l*h<=0?0:min(l*l,h*h), tl=1+z/6;
   if(2*lo>H*tl+1.e-10)return {a,b,0,0,500000};
   double ym=min({Y*l,Y*h,Z*l,Z*h}),yx=max({Y*l,Y*h,Z*l,Z*h});
   if(4+2*(W+ym)>(4+4*W+R)*tl+1.e-10)return {a,b,1,0,500000};
   double gmin=3/(3+z),gmax=3/(3+u),gmid=12/(12+(l+h)*(l+h));
   double basic=min(6*(1-gmin),.32*gmax);
   auto cost=[](double x){return int(ceil((.5+x+1.e-11)*N));};
   Panel best{a,b,2,0,cost(basic)};
   if(2*hi>L-1.e-10)return best;
   double ma=max({1.,(4+2*(X+yx))/(4+4*X+Q),(2+2*h+2*(X+h*Y))/(4+2*X+6*Y+Q),(2-2*l+2*(X+l*Z))/(4+2*X-6*Z+Q)});
   int m=ma==1?N:int(ceil((ma+1.e-11)*N));
   double r=1.*N*N/m/m;
   int k=6;double w=6*(re*gmax-r);
   if(r<re*gmin-1.e-11){k=re*gmid>=1?3:4;w=6*(min(1.,re*gmid)-r);}
   else if(r>re*gmax+1.e-11){k=5;w=.5*(re*gmid-r);}
   if(cost(w)<best.w)best={a,b,k,m,cost(w)};
   return best;
 }
 long long opt(Row& r,int a,int b,int step,long long price){
   auto v=val(a,b); long long cost=v.charge()+price;
   if(step>1&&v.k>1){
     int sz=r.size(); int m=(a+b)/2;
     auto left=opt(r,a,m,step/2,price),right=opt(r,m,b,step/2,price);
     if(left+right<cost)return left+right;
     r.resize(sz);
   }
   r.push_back(v);return cost;
 }
};
using Grid=array<Row,6>;
long long compute(Tile v,int step,long long price, Grid& grid){
 long long cost=0;
 for(int n=0;n<6;n++){
  auto &r=grid[n]; r.clear();Wedge w(v,n);
  r.score=w.opt(r,-D,D,step,price);cost+=r.score-price*r.size();
 }
 return cost;
}
int nb=0,nc=0,kind[7];
constexpr long long top=6LL*D*1012900;
void visit(Tile v,int dep){
 Grid g;long long z=compute(v,2048,0,g);
 if((z>top || (z>top-6LL*D*500&&dep<12)) && dep<24){
   int j=(v.a+v.b)/2,i=(v.l+v.h)/2;
   Tile a{v.a,j,v.l,v.h},b{j,v.b,v.l,v.h},l{v.a,v.b,v.l,i},r{v.a,v.b,i,v.h};
   auto test=[&](Tile x){return compute(x,256,0,g);};
   if(v.h-v.l<=1 || (v.b-v.a>=2 && test(a)+test(b) < test(l)+test(r))){
      cout<<"j "<<j<<"\n";visit(a,dep+1);visit(b,dep+1);
   }else{cout<<"i "<<i<<"\n";visit(l,dep+1);visit(r,dep+1);}
   return;
 }
 if(z>top){cerr<<"fail "<<v.a<<" "<<v.b<<" "<<v.l<<" "<<v.h<<" "<<z<<endl;exit(2);}
 long long a=0,b=D*10000;
 for(int i=0;i<18;i++){
   long long m=(a+b)/2;if(compute(v,2048,m,g)>top)b=m;else a=m;
 }
 z=compute(v,2048,a,g);nb++;
 cout<<"box "<<v.a<<" "<<v.b<<" "<<v.l<<" "<<v.h<<" "<<z<<"\n";
 for(auto &r:g){
   nc+=r.size();
   for(auto p:r){kind[p.k]++;cout<<p.b<<" "<<p.k<<" "<<p.m<<" "<<p.w<<" ";}
   cout<<"\n";
 }
}
int main(){
 visit({110,1024,0,5462},0);
 cerr<<"boxes "<<nb<<" panels "<<nc<<"\n";
 for(int i:kind) cerr<<i<<" ";
 cerr<<"\n";
}
