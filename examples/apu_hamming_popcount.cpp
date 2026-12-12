// Portable C++17 reference. Read two rows of eight hexadecimal uint32 words per query.
#include <array>
#include <cstdint>
#include <iostream>

using Descriptor = std::array<std::uint32_t, 8>;

unsigned hamming256(const Descriptor& a,const Descriptor& b) {
  unsigned d=0;
  for (std::size_t i=0;i<a.size();++i) {
    auto x=a[i]^b[i];
    while (x) { x &= x-1u; ++d; }
  }
  return d;
}

int main() {
  Descriptor a{}, b{};
  std::cin >> std::hex;
  while (std::cin >> a[0]) {
    for(std::size_t i=1;i<a.size();++i) if(!(std::cin >> a[i])) return 2;
    for(auto &x:b) if(!(std::cin >> x)) return 2;
    std::cout << hamming256(a,b) << '\n';
  }
  return std::cin.eof()?0:2;
}
