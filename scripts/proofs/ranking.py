"""Rank fragments by repeated, source-attributed proof steps in distinct declarations."""
from bisect import bisect_left
from collections import Counter, defaultdict
from itertools import combinations
import json
import re


MIN_DECLARATIONS = 3


def read_steps(path):
    by_decl = defaultdict(set)
    with path.open() as stream:
        for decl, (span, (kind, (name, head))) in map(json.loads, stream):
            by_decl[decl].add((tuple(span), kind, name, head))
    return {n: sorted(events) for n, events in by_decl.items()}


def source_text(lines, span):
    a, c, b, e = span[:4]
    if a == b:
        return lines[a-1][c:e]
    return '\n'.join([lines[a-1][c:], *lines[a:b-1], lines[b-1][:e]])


def site_steps(group, site, lines, events):
    # Within one declaration a step earns one vote, regardless of span count.
    evidence = defaultdict(dict)
    rules = set(group['rules'])
    rules.update(re.sub(r'\._simp_\d+$', '', name) for name in group['rules'])
    for j, span in enumerate(site[1]):
        text = source_text(lines, span)
        if span[4] == 'tactic' and ('\n' in text or ';' in text):
            continue  # a block-level assignment alone does not locate an authored step
        start, end = tuple(span[:2]), tuple(span[2:4])
        lo = bisect_left(events, (start,))
        for k in range(lo, len(events)):
            r, kind, name, head = events[k]
            if r[:2] >= end:
                break
            if r[2:] > end:
                continue
            if kind == 'rule':
                if name not in rules:
                    continue
                # Lean also attaches constant references to notation and macros.
                token = source_text(lines, r).lstrip('.').removeprefix('_root_.')
                if token == 'rfl' or not (name == token or name.endswith('.' + token)):
                    continue
                label = name
            elif kind == 'construct':
                if head not in rules and '(' + head + ' ' not in group['term']:
                    continue
                label = f'Construct {name} via {head}'
            elif kind == 'unpack':
                if not any('(' + head + '.' + suffix + ' ' in group['term']
                           for suffix in ('casesOn', 'recOn', 'rec', 'elim')):
                    continue
                label = f'Unpack {name} via {head}'
            else:
                continue
            evidence[label].setdefault(j, set()).add(r)
    return evidence


def composition_score(sites):
    """Count each co-located pair or representation once per declaring theorem."""
    counts = Counter()
    for site in sites:
        by_span = defaultdict(list)
        seen = set()
        for step, spans in site[6].items():
            if step.startswith(('Construct ', 'Unpack ')):
                seen.add((step,))
            for span in spans:
                by_span[span].append(step)
        for steps in by_span.values():
            seen.update(combinations(sorted(steps), 2))
        counts.update(seen)
    return [(list(steps), n) for steps, n in sorted(counts.items(), key=lambda p: (-p[1], p[0]))
            if n >= MIN_DECLARATIONS]


def rank_groups(groups, declarations, files, events_by_file):
    equal_evidence = defaultdict(list)
    for ident, group in sorted(enumerate(groups), key=lambda entry: -entry[1]['size']):
        group['score'] = 0
        group['rankSteps'] = {}
        group['stepScore'] = 0
        group['compositions'] = []
        group.pop('nestedIn', None)
        group.pop('rankNested', None)
        for site in group['sites']:
            del site[6:]
        if len(group['sites']) < MIN_DECLARATIONS:
            continue
        counts = Counter()
        credits = []
        for site in group['sites']:
            decl = declarations[site[0]]
            f = decl['file']
            evidence = site_steps(group, site, files[f]['source'],
                                  events_by_file.get(f, {}).get(decl['name'], []))
            counts.update(evidence.keys())
            credits.append(evidence)
        shared = {label: n for label, n in sorted(counts.items(), key=lambda p: (-p[1], p[0]))
                  if n >= MIN_DECLARATIONS}
        group['rankSteps'] = shared
        group['stepScore'] = sum(n-1 for n in shared.values())
        if not shared:
            continue
        signature = []
        for site, evidence in zip(group['sites'], credits):
            credited = {label: sorted(ranges) for label, ranges in evidence.items() if label in shared}
            site[6:] = [credited]
            for label in sorted(credited):
                tokens = {r for rs in evidence[label].values() for r in rs}
                signature.append((site[0], label, tuple(sorted(tokens))))
        components = composition_score(group['sites'])
        group['compositions'] = components
        group['score'] = sum(n-1 for _, n in components)
        # A nested subtree can describe exactly the same authored tokens at every caller.
        same = equal_evidence[tuple(sorted(signature)), group['score']]
        for outer in same:
            if group['term'] in groups[outer]['term']:
                group['nestedIn'] = outer
                break
        else:
            same.append(ident)
