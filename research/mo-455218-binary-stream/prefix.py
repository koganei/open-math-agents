"""Generate the first m bits of a single prefix-universal binary stream."""
import argparse

SEED = b"001110110001000001101010010111110011"


def high_tour(n):
    """Visit precisely the n-bit words having at least two ones, from the all-ones vertex."""
    vertices = 1 << (n-1)
    mask = vertices-1
    u = mask
    used = bytearray(vertices)
    for _ in range((1 << n) - n - 1):
        state = used[u]
        if state == 0 and u.bit_count() >= 2:
            b = 0
            used[u] = 1
        else:
            assert state < 2 and u
            b = 1
            used[u] = 2
        u = ((u << 1) | b) & mask
        yield 48+b
    assert u == mask


def stage(n):
    if (n-6) % 5 == 0:
        # Supply every word with zero or one 1 through the next four orders too.
        yield from b"0"*(n+4) + b"1" + b"0"*(n+4) + b"1"*(n-1)
    else:
        # The preceding tour ends in n-2 ones.
        yield 49
    yield from high_tour(n)


def prefix(m):
    if m < 0:
        raise ValueError("prefix length must be nonnegative")
    bits = bytearray(SEED[:m])
    n = 6
    while len(bits) < m:
        for bit in stage(n):
            bits.append(bit)
            if len(bits) == m:
                break
        n += 1
    return bytes(bits)


def verify(order):
    data = prefix(1 << (order+1))
    assert data[:2] == b"00"
    for n in range(1,order+1):
        mask = (1 << n)-1
        seen = bytearray(mask+1)
        w = 0
        for i,b in enumerate(data[:1 << (n+1)]):
            w = ((w << 1) | (b-48)) & mask
            if i+1 >= n:
                seen[w] = 1
        assert all(seen), n
    for n in range(6,order+1):
        bits = high_tour(n)
        w = (1 << (n-1)) - 1
        seen = bytearray(1 << n)
        for b in bits:
            w = ((w << 1) | (b-48)) & ((1 << n)-1)
            assert w.bit_count() >= 2 and not seen[w]
            seen[w] = 1
        assert sum(seen)==(1 << n)-n-1
    for p in range(5,order+1,5):
        start = (1 << p)-2
        assert b"0"*(p+1) in data[start:start+(1 << p)]
    print(f"Every word at each order 1 through {order} occurs by its own deadline.")
    print("Exact restricted tours and repeated zeros in the prescribed blocks also matched.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("length",type=int,nargs="?")
    parser.add_argument("--check",type=int,metavar="ORDER")
    args = parser.parse_args()
    if args.check is not None:
        if args.check < 1:
            parser.error("order must be positive")
        verify(args.check)
    if args.length is not None:
        print(prefix(args.length).decode("ascii"))
    if args.length is None and args.check is None:
        parser.print_help()
