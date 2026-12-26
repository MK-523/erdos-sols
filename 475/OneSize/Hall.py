"""Alternating-sum coefficients for uniform rank constraints over prime fields."""
from math import comb, gcd

def alternating(exponents):
    n = 1 + len(exponents)
    d = n * (n - 1) // 2
    assert sum(exponents) == d
    choose = [[comb(x, i) if i <= x else 0 for i in range(n)] for x in range(d+1)]
    # Bit j stands for a power j placed in the exponent permutation.
    # The final power must be 0, so never use it earlier.
    full = (1 << n) - 2
    states = {0: (1, 0)}
    for b in exponents:
        next_states = {}
        for mask, (value, leftover) in states.items():
            h = leftover + b
            free = full ^ mask
            term = choose[h]
            while free:
                bit = free & -free
                free -= bit
                j = bit.bit_length()-1
                if j > h: break
                weight = term[j] * value
                if (mask >> j).bit_count() & 1:
                    weight = -weight
                new = mask | bit
                if new in next_states: weight += next_states[new][0]
                next_states[new] = (weight, h-j)
        states = next_states
    return abs(states[full][0])

def main():
    for k in range(1,11):
        first = alternating([k]*(2*k-1))
        second = alternating([k, 2*k]+[k]*(2*k-2))
        g = gcd(first, second)
        for i in range(2, 2*k+1):
            while g % i == 0:
                g //= i
        print(k, first, second, g, flush=True)
        assert g == 1

if __name__ == '__main__':
    main()
