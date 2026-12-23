"""
Decide which course of the cairn each stone lies in. The one rule: a stone lies
above every stone it uses. Within that, the pile should taper to a single
capstone.
"""

CAPSTONE = 'fermat_two_squares'


def lay(stones):
    """stones: list of (name, names it uses), in book order, axioms left out.
    Returns the courses from the ground up, each a list of names."""
    names = [n for n, _ in stones]
    uses = {n: [u for u in us if u in set(names)] for n, us in stones}
    above = {n: [] for n in names}
    for n in names:
        for u in uses[n]:
            above[u].append(n)
    reach = {}                      # longest chain still to come above a stone
    for n in reversed(names):
        reach[n] = 1 + max([reach[a] for a in above[n]] or [0])
    height = max(reach.values()) + 4
    scale = 8.0
    while True:                     # as few stones to a course as will still fit them all
        caps = [max(1, round(scale * (1 - (i / height) ** 2.2))) for i in range(height)]
        got = fill(names, uses, reach, caps)
        if got:
            return got
        scale += 0.5


def fill(names, uses, reach, caps):
    left, down, courses = list(names), set(), []
    order = {n: i for i, n in enumerate(names)}
    for cap in caps:
        ready = [n for n in left if n != CAPSTONE and all(u in down for u in uses[n])]
        ready.sort(key=lambda n: (-reach[n], order[n]))
        row = ready[:cap]
        if not row:
            break
        courses.append(row)
        down.update(row)
        left = [n for n in left if n not in down]
    if left != [CAPSTONE]:
        return None
    return courses + [left]
