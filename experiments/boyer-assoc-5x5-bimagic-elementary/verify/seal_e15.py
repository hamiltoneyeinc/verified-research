#!/usr/bin/env python3
"""Pilot B: Seal elementary torsion & 2-isogeny local obstructions for E_1, E_3, and the newly patched E_15."""
import subprocess, math
from fractions import Fraction

gp_code = """
Ds = [1, 3, 15];
Ps = [5, 7, 11, 13, 17, 19];
for(i=1, #Ds,
  D = Ds[i];
  E = ellinit([0, -D, 0, -4*D^2, 4*D^3]);
  print("E_", D, ": tors=", elltors(E), " rank=", ellrank(E));
  for(j=1, #Ps,
    p = Ps[j];
    if(D % p != 0,
      print("   #E_", D, "(F_", p, ") = ", ellcard(E, p));
    );
  );
);
quit;
"""
p = subprocess.run(["gp", "-q"], input=gp_code, capture_output=True, text=True, timeout=30)
print(p.stdout)

# Check E_15_prime homogeneous space d=3 (N^2 = 3 U^4 - 150 U^2 V^2 + 675 V^4) across odd primes!
for L in [7, 11, 13, 17, 19, 27, 81]:
    sq = set((x*x) % L for x in range(L))
    sols = 0
    for U in range(L):
        for V in range(L):
            if math.gcd(math.gcd(U, V), L) != 1: continue
            val = (3*pow(U,4,L) - 150*U*U*V*V + 675*pow(V,4,L)) % L
            if val in sq: sols += 1
    print(f"E_15_prime d=3 mod {L:2d}: primitive local solutions = {sols}")

# Check ALL 4 torsion points of E_15: O_inf, (15,0), (30,0), (-30,0) -> u = 30/X
for Xv in [15, 30, -30]:
    u = Fraction(30, Xv)
    print(f"E_15 torsion ({Xv}, 0) -> u = {u} (branch root / vanishing denom)")
