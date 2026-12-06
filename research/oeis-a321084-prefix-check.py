"""Exact computation for OEIS A321084. Requires gmpy2 and python-flint.

Example: python3 enumerate.py 40000 3000
Each discarded prefix has a failing congruence at a divisor of q. Every
survivor gets the full Fermat test, and FLINT proves primality of each pass.
"""
from argparse import ArgumentParser
from math import isqrt, prod
from flint import fmpz
from gmpy2 import gcd, mpz, powmod


def primes_up_to(bound):
    sieve = bytearray([1]) * (bound + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(bound) + 1):
        if sieve[p]:
            count = (bound - p*p) // p + 1
            sieve[p*p::p] = bytes(count)
    return [p for p in range(2, bound+1) if sieve[p]]


def has_failing_divisor(q, primes, product):
    common = gcd(q, product)
    for p in primes:
        if common == 1:
            break
        if common % p:
            continue
        modulus = p*p if q % (p*p) == 0 else p
        phi = (modulus // p) * (p-1)
        if pow(2, int((q-1) % phi), modulus) != 1:
            return True
        common //= p
    return False


def run(bound, factor_bound):
    primes = primes_up_to(bound)
    factors = primes_up_to(factor_bound)[1:]
    product = prod(factors)
    local = 0
    q = mpz(1)
    for n, p in enumerate(primes, 1):
        q += mpz(1) << (p-1)
        if has_failing_divisor(q, factors, product):
            local += 1
        elif powmod(2, q-1, q) == 1:
            print("PASS", n, p, "proven_prime", bool(fmpz(int(q)).is_prime()), flush=True)
    print("checked", len(primes), "last_prime", primes[-1], "local", local, "full", len(primes)-local)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("prime_bound", type=int)
    parser.add_argument("factor_bound", type=int)
    args = parser.parse_args()
    if min(args.prime_bound, args.factor_bound) < 2:
        parser.error("both bounds must be at least 2")
    run(args.prime_bound, args.factor_bound)
