// Input: lattice (0 square, 1 hexagonal), odd row count, odd diameter.
// Output: exact point count and sum of 36 times squared normalized radius.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>

using integer = std::int64_t;
using wide = __int128_t;

std::string decimal(wide n) {
    std::string result;
    do {
        result += static_cast<char>('0' + n % 10);
        n /= 10;
    } while (n);
    std::reverse(result.begin(), result.end());
    return result;
}

// For x=6j+C the horizontal set is symmetric: C=0 or 3 modulo 6.
bool count(int hex, integer rows, integer diameter) {
    if ((hex != 0 && hex != 1) || rows < 1 || rows % 2 != 1 ||
        diameter < rows || diameter % 2 != 1 || diameter > 200000000)
        return false;
    integer total = 0;
    wide moment = 0, vertical_sum = 0;
    const integer radius2 = 9 * diameter * diameter;
    for (integer sign : {1,-1}) {
        integer reach = 3 * diameter;
        for (integer i = (sign == 1 ? 0 : 1); i <= rows / 2; ++i) {
            integer n = i * sign;
            integer vertical = hex ? 3*(3*n+1)*(3*n+1) : 36*n*n;
            integer available = radius2 - vertical;
            while (reach*reach > available && reach >= 0) --reach;
            if (reach < 0) return false;
            bool shifted = !hex || (i % 2 == 0);
            integer pairs = shifted ? (reach+3)/6 : reach/6;
            integer width = shifted ? 2*pairs : 2*pairs+1;
            if (!width) return false;
            // Centred arithmetic progression of spacing 6.
            moment += wide(width)*(vertical + 3*(wide(width)*width-1));
            vertical_sum += wide(width)*(hex ? 3*n+1 : 6*n);
            total += width;
        }
    }
    std::cout << total << ' ' << decimal(moment) << ' ' << decimal(vertical_sum<0?-vertical_sum:vertical_sum) << '\n' << std::flush;
    return true;
}

int main() {
    int hex;
    integer rows, width;
    while (std::cin >> hex >> rows >> width)
        if (!count(hex, rows, width)) return 2;
    return std::cin.eof() ? 0 : 1;
}
