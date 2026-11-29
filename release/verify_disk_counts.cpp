// Independent count by vertical columns, with the horizontal strip clipped.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>

using i64 = std::int64_t;
using i128 = __int128_t;

i64 floor_div(i64 n, i64 d) {
    return n/d - (n%d < 0);
}

std::string format(i128 n) {
    std::string out;
    do { out += char('0'+n%10); n /= 10; } while(n);
    std::reverse(out.begin(),out.end());
    return out;
}

int main() {
    int lattice;
    i64 m,w;
    while (std::cin >> lattice >> m >> w) {
        if (lattice<0 || lattice>1 || m<1 || w<m || w>200000000 || m%2==0 || w%2==0) return 2;
        i64 count=0, root=2*w, k=m/2;
        i128 energy=0, vertical_sum=0;
        for (i64 s=lattice?0:1; s<=w; s+=lattice?1:2) {
            i64 rem=(w*w-s*s)*(lattice?3:1);
            while (root*root>rem) --root;
            i64 low,high,step;
            if (lattice) {
                low=std::max(-k,-floor_div(root+1,3));
                high=std::min(k,floor_div(root-1,3));
                if ((low+s-1)%2) ++low;
                step=2;
            } else {
                high=std::min(k,root/2);
                low=-high;
                step=1;
            }
            if (high<low) continue;
            i64 n=(high-low)/step+1;
            i64 start=lattice?3*low+1:6*low;
            i64 stride=lattice?3*step:6*step;
            i128 tri=i128(n)*(n-1)/2;
            i128 squares=tri*(2*n-1)/3;
            i128 vertical=i128(n)*start*start+2*i128(start)*stride*tri
                          +i128(stride)*stride*squares;
            int sides=s==0?1:2;
            energy+=sides*(i128(n)*9*s*s+(lattice?3:1)*vertical);
            vertical_sum+=sides*(i128(n)*start+stride*tri);
            count+=sides*n;
        }
        std::cout << count << ' ' << format(energy) << ' ' << format(vertical_sum<0?-vertical_sum:vertical_sum) << '\n' << std::flush;
    }
    return std::cin.eof()?0:1;
}
