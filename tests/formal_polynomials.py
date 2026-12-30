"""Independent checks of signed polynomial rewrites and the one-observation identity."""

from collections import Counter


# Sorted multisets of variables index the coefficients. Negative entries
# are essential here. Counter's + operation drops them.
DIFFERENCE = {("a", "a", "x", "x"): -1, ("a", "x", "y"): 2,
              ("t", "t", "x", "x"): 1, ("t", "x", "y"): -2}


def product(p, q):
    result = Counter()
    for left, a in p.items():
        for right, b in q.items():
            result[tuple(sorted(left + right))] += a * b
    return result


def polynomial(term, domain, names):
    op, typ, *args = term
    if typ != domain:
        raise ValueError("Mixed polynomial domains")
    if op == "number":
        [digits] = args
        return Counter({(): int(digits)})
    if op == "reference":
        [binder] = args
        return Counter({(names[binder],): 1})
    if op in ("^ 2", "neg"):
        [base] = args
        p = polynomial(base, domain, names)
        if op == "^ 2":
            return product(p, p)
        return Counter({k: -v for k, v in p.items()})
    p, q = (polynomial(arg, domain, names) for arg in args)
    if op == "*":
        return product(p, q)
    if op == "+":
        p.update(q)
    elif op == "-":
        p.subtract(q)
    else:
        raise ValueError(f"Unexpected polynomial operation {op}")
    return p


def audit_links(test, trace, domain, names):
    """Check both sides of each rewrite and every structural edge."""
    test.assertEqual(trace["name"], "algebraic normalization")
    test.assertEqual(trace["goal"], trace["reduced"])
    links = trace["links"]
    test.assertEqual(trace["root"], len(links) - 1)
    test.assertEqual(links[-1]["goal"], trace["goal"])
    test.assertLessEqual(len(links), 512)
    test.assertLessEqual(trace["work"], trace["budget"])
    stack = []
    for index, link in enumerate(links):
        op, typ, left, right = link["goal"]
        test.assertEqual((op, typ), ("=", "Prop"))
        test.assertEqual(polynomial(left, domain, names), polynomial(right, domain, names), index)
        test.assertIsNone(link["source"])
        for child in reversed(link["inputs"]):
            test.assertEqual(stack.pop(), child)
            test.assertIn(links[child]["term"], link["term"])
        stack.append(index)
        inputs = [links[i]["goal"][2:] for i in link["inputs"]]
        rule = link["rule"]
        if rule == "Eq.trans":
            (a, b), (c, d) = inputs
            test.assertEqual([a, b, d], [left, c, right])
        elif rule == "Eq.symm":
            test.assertEqual(inputs, [[right, left]])
        elif rule in ("congr", "congrFun", "congrArg"):
            test.assertEqual(left[:2], right[:2])
            test.assertEqual(len(left), len(right))
            if rule == "congr":
                test.assertEqual(inputs, [[left[2], right[2]], [left[3], right[3]]])
            elif rule == "congrFun":
                test.assertEqual(inputs, [[left[2], right[2]]])
                test.assertEqual(left[3], right[3])
            else:
                test.assertEqual(inputs, [[left[-1], right[-1]]])
                test.assertEqual(left[:-1], right[:-1])
        else:
            test.assertEqual(inputs, [])
            zero, one, two = (["number", domain, n] for n in "012")
            if rule == "neg_zero":
                test.assertEqual([left, right], [["neg", domain, zero], zero])
                test.assertEqual(link["term"], "_root_.neg_zero")
            elif rule == "one_add_one_eq_two":
                test.assertEqual([left, right], [two, ["+", domain, one, one]])
                test.assertEqual(link["term"], "_root_.Eq.symm _root_.one_add_one_eq_two")
            elif rule in ("zero_mul", "mul_zero"):
                test.assertEqual(left[:2], ["*", domain])
                test.assertEqual(left[2 if rule == "zero_mul" else 3], zero)
                test.assertEqual(right, zero)
                test.assertTrue(link["term"].startswith("_root_.MulZeroClass." + rule + " "))
            else:
                test.assertTrue(link["term"].startswith("_root_." + rule + " "))
    test.assertEqual(stack, [trace["root"]])


def audit(test, trace, domain, names):
    audit_links(test, trace, domain, names)
    links = trace["links"]
    [first, last] = links[-1]["inputs"]
    test.assertEqual(links[last]["rule"], "Eq.symm")
    ordered = links[first]["goal"][3]
    test.assertEqual(ordered, links[last]["goal"][2])
    test.assertEqual({k: v for k, v in polynomial(ordered, domain, names).items() if v}, DIFFERENCE)
    # The x*y terms occur twice on each side of the sign change.
    parts = []
    while ordered[0] == "+":
        parts.append(polynomial(ordered[2], domain, names))
        ordered = ordered[3]
    parts.append(polynomial(ordered, domain, names))
    test.assertCountEqual(parts, [Counter({k: 1 if v > 0 else -1})
                                  for k, v in DIFFERENCE.items() for _ in range(abs(v))])
    print(" ", domain, len(links), "links", trace["work"], "work units", DIFFERENCE, flush=True)
