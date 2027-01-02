#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <vector>
using namespace std;
using I=__int128_t;
int main(){
 uint64_t count=0;
 for(int h=3; h<=8;h++){
  cout<<"n "<<2*h<<": ";
  for(int b=2;b<=25;b++){
   vector<I> p(2*h);p[0]=1;for(int i=1;i<2*h;i++)p[i]=p[i-1]*b;
   vector<int> d(h,0);vector<I> w(h);
   for(int i=0;i<h;i++)w[i]=p[2*h-1-i]-p[i];
   uint64_t hits=0;
   function<void(int,int,I)> rec=[&](int i,int hi,I x){
    if(i==h-1){
     count++;vector<int> s(2*h);
     for(auto &v:s){v=x%b;x/=b;}
     sort(s.begin(),s.end(),greater<int>());
     for(int j=0;j<h;j++)if(s[j]-s[2*h-1-j]!=d[j])return;
     hits++;return;
    }
    for(int q=1;q<=hi;q++){d[i]=q;rec(i+1,q,x+q*w[i]);}
   };
   rec(0,b-1,0);if(hits)cout<<b<<":"<<hits<<" ";
  }
  cout<<"\n";
 }
 cout<<"Checked "<<count<<" nonzero t=1 difference vectors.\n";
}
