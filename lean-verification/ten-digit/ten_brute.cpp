#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
using namespace std;
using I=__int128_t;
bool predicted(int b) {
    return b==2||b==4||b==8||b==16||b%3==0||b%15==10||b%21==13||b%31==18||b%31==19||b%31==24||b%33==26||b%35==6||b%45==26||b%51==28||b%51==31;
}
int main(){
 uint64_t checked=0, total=0;
 for(int b=2;b<=60;++b){
  array<I,10> p; p[0]=1;for(int i=1;i<10;++i)p[i]=p[i-1]*b;
  array<I,5> w; for(int i=0;i<5;++i)w[i]=p[9-i]-p[i];
  int hits=0;
  for(int a=1;a<b;++a)for(int c=0;c<=a;++c)for(int d=0;d<=c;++d)for(int e=0;e<=d;++e)for(int f=0;f<=e;++f){
   I x=a*w[0]+c*w[1]+d*w[2]+e*w[3]+f*w[4];array<int,10> digits;
   for(int i=0;i<10;i++){digits[i]=x%b;x/=b;}
   sort(digits.begin(),digits.end(),greater<int>());
   ++checked;
   if(digits[0]-digits[9]==a&&digits[1]-digits[8]==c&&digits[2]-digits[7]==d&&digits[3]-digits[6]==e&&digits[4]-digits[5]==f){++hits;++total;}
  }
  if((hits>0)!=predicted(b)){cerr<<"MISMATCH "<<b<<" "<<hits<<"\n";return 1;}
  cout<<b<<":"<<hits<<" ";
 }
 cout<<"\nPASS, checked "<<checked<<" nonzero difference vectors, "<<total<<" fixed points\n";
}
