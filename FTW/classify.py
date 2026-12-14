"""Exact determinant and positivity certificates for the FTW m = 3 classification.

Requires SymPy. The Lean proof uses a linear combination in place of
determinant evaluation and its own positive decompositions for all signs.
"""
from sympy import Matrix, Poly, Rational, cancel, symbols

a, b, r, x = symbols("a b r x")
q = 1 - r
M = Matrix([
    [1+a-r**2, -a, -r*a, 0, 0, 0],
    [0, 1+a, -r**2, -b, 0, -r*b],
    [-q, -r, 1+a, 0, -b, 0],
    [0, 0, 0, 1+b, 0, -r**2],
    [0, -q, 0, -r, 1+b, 0],
    [0, 0, -q, 0, -r, 1+b],
])
D = M.det(method="domain-ge").expand()
M[:, 5] = Matrix([1, 1, 0, 1, 0, 0])
N = M.det(method="domain-ge").expand()
assert Poly(D, b).degree() == 3 and Poly(N, b).degree() == 2
n0, n1, n2 = (N.coeff(b, i) for i in range(3))
d0, d1, d2, d3 = (D.coeff(b, i) for i in range(4))
C0 = n0*d1 - n1*d0
C1 = n0*d2 - n2*d0
C2 = n1*d2 - n2*d1


def certificate(polynomial):
    h = Poly(polynomial, r).degree()
    positive = Poly(cancel((1+x)**h * polynomial.subs(r, x/(1+x))), a, x)
    assert min(positive.coeffs()) > 0
    return h, len(positive.terms()), min(positive.coeffs())


if __name__ == "__main__":
    names = "n0 n1 n2 d0 d1 d2 d3 C1 C2 C0+a*C1".split()
    for name, h in zip(names, (n0, n1, n2, d0, d1, d2, d3, C1, C2, C0 + a*C1)):
        print(name, certificate(h))
    assert C0.expand().coeff(r, 0) == 0
    assert C0.expand().coeff(r, 1) == -a - 2*a**2
    test = (N*D.diff(b)-D*N.diff(b)).subs({a: Rational(1, 5), r: Rational(1, 25)})
    assert test.subs(b, Rational(11694, 5000000)) < 0
    assert test.subs(b, Rational(11695, 5000000)) > 0
    print('Unique maximizing p lies in (0.011694, 0.011695).')
