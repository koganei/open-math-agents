"""Exact divisor partitions of a*p**e for a supplied prime p coprime to a.

Tables store one Newton expansion for each residue modulo a.  Intermediate
tables have at most a*(e+1)*tau(a) entries, regardless of p.
"""
from argparse import ArgumentParser
from math import gcd, isqrt
import sys


def divisor_list(a):
    low, high = [], []
    for d in range(1, isqrt(a) + 1):
        if a % d == 0:
            low.append(d)
            if d*d != a:
                high.append(a//d)
    return low + high[::-1]


def apply_coins(values, weights):
    """Convolve in place with product_{d in weights} 1/(1-z**d)."""
    for d in weights:
        for total in range(d, len(values)):
            values[total] += values[total-d]


def forward_column(values):
    column = []
    while values:
        column.append(values[0])
        values = [y-x for x, y in zip(values, values[1:])]
    return column


def newton_value(column, argument):
    # C(n,k+1) / C(n,k) = (n-k)/(k+1).
    result = 0
    coefficient = 1
    for k in range(min(len(column), argument+1)):
        result += column[k] * coefficient
        coefficient = coefficient * (argument-k) // (k+1)
    return result


def layered_count(a, p, e):
    """Evaluate the formal radix recurrence. Integer bases including 0 are allowed.

    For a prime base coprime to the cofactor this returns A018818(a*p**e).
    At other bases these values can be used as interpolation samples.
    """
    if a < 1 or p < 0 or e < 0:
        raise ValueError("require a positive cofactor and nonnegative base and exponent")
    ds = divisor_list(a)
    table = None
    for j in range(e+1):
        length = a+1 if j == e else a*(j+1)*len(ds)
        if j == 0:
            values = [1] + [0]*(length-1)
        else:
            def sample(m):
                quotient, residue = divmod(p*m, a)
                return newton_value(table[residue], quotient)
            values = [sample(m) for m in range(length)]
        apply_coins(values, ds)
        if j < e:
            table = [forward_column(values[r::a]) for r in range(a)]
    return values[a]


def base_column(a, b, e):
    """Newton coefficients in k for p=b+a*k. b may be any nonnegative offset."""
    size = len(divisor_list(a))
    degree = size*e*(e+1)//2-e
    return forward_column([layered_count(a, b+a*k, e) for k in range(degree+1)])


def certified_small_prime(n):
    """Deterministic Miller-Rabin for n below 2**64."""
    if n < 2:
        return False
    witnesses = [2, 325, 9375, 28178, 450775, 9780504, 1795265022]
    d = n-1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for base in witnesses:
        if base % n == 0:
            continue
        x = pow(base, d, n)
        if x == 1 or x == n-1:
            continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1:
                break
        else:
            return False
    return True


def check_prime(p, assume):
    if p < 2**64:
        return certified_small_prime(p)
    length = p.bit_length()
    if p+1 == 1 << length and certified_small_prime(length):
        s = 4
        for _ in range(length-2):
            s = (s*s-2) % p
        return s == 0
    if assume:
        return True
    raise ValueError("supply --assume-prime for a certified prime above 2^64 outside the Mersenne case")


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("cofactor", type=int)
    parser.add_argument("prime", type=int)
    parser.add_argument("exponent", type=int)
    parser.add_argument("--assume-prime", action="store_true", help="accept an externally checked prime above 2^64")
    parser.add_argument("--coefficients", action="store_true", help="print Newton coefficients for the prime residue")
    args = parser.parse_args()
    a, p, e = args.cofactor, args.prime, args.exponent
    if a < 1 or p < 2 or e < 0 or gcd(a,p) != 1:
        parser.error("require a positive cofactor coprime to the base and a nonnegative exponent")
    try:
        if not check_prime(p, args.assume_prime):
            parser.error("the supplied base is composite")
    except ValueError as ex:
        parser.error(str(ex))
    if args.coefficients:
        print(base_column(a, p % a, e))
    else:
        print(layered_count(a,p,e))


if __name__ == "__main__":
    main()

