"""Independent coefficient extraction and finite certificates for the prime-power cofactor method."""
import hashlib
import importlib.util
from math import comb, factorial, gcd, prod
from pathlib import Path

here = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("tower", here/"tower.py")
tower = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tower)


def divisors(n):
    return [d for d in range(1,n+1) if n%d == 0]


def coins(n, ds):
    row = [1]+[0]*n
    for d in ds:
        for i in range(d,n+1):
            row[i] += row[i-d]
    return row


def multiply(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return out


def numerator_count(a,p,e):
    """Represent a sequence by N(z)/(1-z**a)**h and decimate its coefficients."""
    ds = divisors(a)
    unit = [1]
    for d in ds:
        unit = multiply(unit,[int(i%d==0) for i in range(a-d+1)])
    numerator = unit
    h = len(ds)

    def coefficient(m):
        return sum(numerator[i]*comb((m-i)//a+h-1,h-1)
                   for i in range(m%a,min(m+1,len(numerator)),a))

    for _ in range(e):
        # Each residue is a polynomial of degree at most h-1 on all
        # nonnegative indices. Multiplication by (1-z**a)**h kills its tail.
        picked = [coefficient(p*m) for m in range(a*h)]
        reduced = [sum((-1)**i*comb(h,i)*picked[m-a*i]
                       for i in range(min(h,m//a)+1)) for m in range(a*h)]
        numerator = multiply(reduced,unit)
        h += len(ds)
    return coefficient(a)


def finite_bounds(a,p,e):
    ds = divisors(a)
    sizes = coins(a,ds)
    t = len(ds)
    r = e*t-1
    degree = t*e*(e+1)//2-e
    budget = e*sum(ds)-1
    fixed = factorial(r)*prod(ds)**e
    count = tower.layered_count(a,p,e)
    moment = lambda scale, shift: sum(z*(scale*(a-j)+shift)**r for j,z in enumerate(sizes))
    leading = moment(1,0)
    assert p**degree*leading <= fixed*count
    assert p**r*fixed*count <= p**degree*moment(p,budget)
    return leading,fixed,degree


def literal_tests():
    checks = 0
    for n in range(1,1801):
        ds = divisors(n)
        observed = coins(n,ds)[n]
        if n == 1:
            assert tower.layered_count(1,2,0) == observed
            checks += 1
        for p in ds:
            if p < 2 or not tower.certified_small_prime(p):
                continue
            a = n
            e = 0
            while a%p == 0:
                a //= p
                e += 1
            # At least one decomposition of every n. Large cofactors need
            # many residue rows, so use ordinary enumeration there.
            if a<=65 or p==max(x for x in ds if tower.certified_small_prime(x)):
                assert tower.layered_count(a,p,e)==observed,(a,p,e,observed)
                checks += 1
    return checks


def main():
    print(f"Every n from 1 through 1800 agrees with direct coin enumeration, across {literal_tests()} coprime prime-power decompositions.")
    synthetic = families = finite = 0
    for a in range(1,8):
        for p in range(1,8):
            for e in range(4):
                n = a*p**e
                ds = [d*p**j for j in range(e+1) for d in divisors(a)]
                assert tower.layered_count(a,p,e)==coins(n,ds)[n]==numerator_count(a,p,e)
                synthetic += 1
        for b in range(a):
            for e in (1,2,3):
                col = tower.base_column(a,b,e)
                for k in (0,1,len(col),len(col)+4,267):
                    assert tower.newton_value(col,k)==numerator_count(a,b+a*k,e)
                    families += 1
                leading,fixed,degree = finite_bounds(a,17,e)
                # Top forward difference is degree! times the leading
                # coefficient in k, where p=b+a*k.
                assert fixed*col[-1]==leading*factorial(degree)*a**degree
        for p in (2,3,5,17,101):
            for e in (1,2,3,4):
                finite_bounds(a,p,e)
                finite += 1
    print(f"{synthetic} colored-layer checks match direct enumeration and rational generating functions, including composite and overlapping bases.")
    print(f"{families} Newton extrapolations match independent rational coefficient extraction. The top difference matches the volume formula on all 84 residue families.")
    print(f"{finite} explicit two-sided volume bounds hold, including bases sharing factors with the cofactor.")
    # Independent closed p-ary and semiprime formulas.
    for p in (3,5,17,65537,2**127-1):
        assert tower.layered_count(1,p,2)==p+2
        assert tower.layered_count(1,p,3)==1+(p+1)*(p*p+2)//2
        for q in (2,3,5,7):
            if q!=p:
                assert tower.layered_count(q,p,1)==(p*q+p+q+5)//2
        k=(p-1)//2
        assert tower.layered_count(2,p,2)==9+72*k+254*comb(k,2)+333*comb(k,3)+144*comb(k,4)
    print("Prime-cube, squarefree semiprime and twice-a-prime-square formulas agree through p = 2^127-1.")
    assert tower.check_prime(2**127-1,False)
    for a,p,e in [(6,7,3),(2,3,10),(6,2**127-1,4),(1,2,128),(30,65537,5)]:
        out = str(tower.layered_count(a,p,e))
        assert int(out) == numerator_count(a,p,e)
        label = str(p) if p.bit_length()<64 else "2^127-1"
        fingerprint = hashlib.sha256(out.encode()).hexdigest()
        value = out if len(out)<70 else f"{len(out)} digits, decimal SHA256 {fingerprint}"
        print(f"a={a}, p={label}, e={e}: {value}")
    for n in range(2,1000):
        expected = len(divisors(n))==2
        assert tower.certified_small_prime(n)==expected
    for n in (341550071728321,3825123056546413051,2**67-1):
        assert not tower.check_prime(n,False)


if __name__ == "__main__":
    main()

