"""Capture-avoiding operations on typed terms from the scope fixtures.

A quantifier stores its operator, result type, identity, domain and body.
A reference stores its operator, type and identity. Other nodes contain
typed children or literal data. Never interpret spelling as an expression.
"""

QUANTIFIERS = ("∀", "∃")


def alpha_key(term, context=()):
    """Keep free identities and binder domains. Ignore only bound spellings."""
    if not isinstance(term, tuple):
        return term
    op, typ, *args = term
    if op == "reference" and args[0] in context:
        return ("bound", typ, context.index(args[0]))
    if op in QUANTIFIERS:
        name, domain, body = args
        return (op, typ, domain, alpha_key(body, (name, *context)))
    return (op, typ, *(alpha_key(arg, context) for arg in args))


def _names(term, *, free):
    if not isinstance(term, tuple):
        return set()
    op, _, *args = term
    if op == "reference":
        return {args[0]}
    if op in QUANTIFIERS:
        name, _, body = args
        inner = _names(body, free=free)
        return inner - {name} if free else inner | {name}
    return set().union(*(_names(arg, free=free) for arg in args))


def substitute(term, replacements):
    """Simultaneously replace free identities with terms of the same type.

    Freshen only the enclosing binders which could capture an inserted
    variable. Internal fresh IDs never authorize changes to external names.
    """
    used = _names(term, free=False) | set(replacements)
    free = {}
    for name, value in replacements.items():
        used.update(_names(value, free=False))
        free[name] = _names(value, free=True)

    def visit(node, active, bound):
        if not isinstance(node, tuple):
            return node
        op, typ, *args = node
        if op == "reference":
            key, = args
            if key in bound:
                return (op, typ, bound[key])
            if key not in active:
                return node
            value = replacements[key]
            if value[1] != typ:
                raise ValueError(f"Substitution for {key} requires {typ}, got {value[1]}")
            return value
        if op in QUANTIFIERS:
            name, domain, body = args
            applicable = (active - {name}) & _names(body, free=True)
            new = name
            if any(name in free[key] for key in applicable):
                i = 0
                while f"{name}#{i}" in used:
                    i += 1
                new = f"{name}#{i}"
                used.add(new)
            return (op, typ, new, domain, visit(body, applicable, {**bound, name: new}))
        return (op, typ, *(visit(arg, active, bound) for arg in args))

    return visit(term, set(replacements), {})
