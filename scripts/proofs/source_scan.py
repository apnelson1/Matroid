"""Source-window matches and witness use sites. All positions are one-based."""
from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, groupby
import re


DECL = re.compile(
    r"^(?:(?:private|protected|noncomputable|public|unsafe|nonrec|partial|local)\s+)*"
    r"(lemma|theorem|def|abbrev|instance|example)\b\s*([^\s:(\[{]+)?"
)
COMMAND = re.compile(
    r"^(?:end|namespace|section|variable|include|omit|open|attribute|set_option|class|"
    r"inductive|structure|axiom|alias|export|notation|macro|syntax|initialize|#\w+)\b|^@\[|^/"
)
LEX = re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"')
BLOCK = re.compile(r'/-|-/')
WORD = re.compile(r"[^\W\d]\w*['₀-₉]*")
BIND = re.compile(r"\b(obtain|rintro|intro|rcases|rify|rename_i|have|let|fun)\b")
PATH = re.compile(r"[^\W\d]\w*'*(?:\.[^\W\d]\w*'*)*")


@dataclass
class Body:
    file: int
    name: str
    lines: list
    start: int


def clean(source):
    """Mask comments and literals, preserving line positions and nested comments."""
    parts = []
    pos = depth = 0
    while pos < len(source):
        match = (BLOCK if depth else LEX).search(source, pos)
        end = match.end() if match else len(source)
        if depth:
            parts.append(" " + "\n" * source.count("\n", pos, end))
        elif match:
            parts.extend((source[pos:match.start()], " " + "\n" * match[0].count("\n")))
        else:
            parts.append(source[pos:])
        if match:
            if match[0] == "/-":
                depth += 1
            elif match[0] == "-/" and depth:
                depth -= 1
        pos = end
    return "".join(parts)


def tactic_bodies(file, source):
    chunk = []
    name = None
    for n, original in enumerate([*clean(source).splitlines(), "end"], 1):
        line = re.sub(r"^(?:@\[[^\]]*\]\s*)+", "", original)
        decl = DECL.match(line)
        if decl or COMMAND.match(original):
            if name:
                for j, (num, text) in enumerate(chunk):
                    marker = re.search(r":=\s*by\b(?![^\n]*[)}]\s*[:(])", text)
                    if marker:
                        lines = [(num, text[marker.end():]), *chunk[j+1:]]
                        lines = [(i, s.strip()) for i, s in lines if s.strip()]
                        if lines:
                            yield Body(file, name, lines, chunk[0][0])
                        break
            chunk = []
            name = (decl[2] or decl[1]) if decl else None
        if name:
            chunk.append((n, line))


def normalize(lines):
    names = {}
    for line in lines:
        for binder in BIND.finditer(line):
            pattern = line[binder.end():].strip()
            if binder[0] == "rcases":
                if " with " not in pattern:
                    continue
                pattern = pattern.split(" with ", 1)[1]
            if binder[0] in {"have", "let"}:
                pattern = pattern.split(" ", 1)[0]
            pattern = re.split(r":=|←|:|=>|;|⟩\s*(?=[^,⟩\s])", pattern)[0]
            for name in WORD.findall(pattern):
                if name not in {"rfl", "with", "by", "in", "at", "of", "_"}:
                    names.setdefault(name, f"@{len(names)}")
    return tuple(WORD.sub(lambda m: names.get(m[0], m[0]), s) for s in lines)


def scan_pairs(bodies, files):
    windows = defaultdict(list)
    for i, body in enumerate(bodies):
        for j in range(len(body.lines) - 3):
            window = [s for _, s in body.lines[j:j+4]]
            if sum(map(len, window)) >= 100:
                windows[files[body.file]["tree"], normalize(window)].append((i, j))
    covered = defaultdict(set)
    offsets = defaultdict(lambda: defaultdict(set))
    frequent = []
    for hits in windows.values():
        if len({i for i, _ in hits}) < 2:
            continue
        for i, j in hits:
            covered[bodies[i].file].update(n for n, _ in bodies[i].lines[j:j+4])
        if len(hits) > 40:
            frequent.append(sorted({i for i, _ in hits}))
        else:
            for (i, a), (k, b) in combinations(hits, 2):
                if i != k:
                    offsets[i, k][b-a].update(range(a, a+4))
    pairs = []
    for (i, k), shifts in offsets.items():
        spans = []
        for delta, positions in shifts.items():
            for _, group in groupby(enumerate(sorted(positions)), lambda x: x[1]-x[0]):
                js = [j for _, j in group]
                spans.append([[bodies[i].lines[j][0] for j in js],
                              [bodies[k].lines[j+delta][0] for j in js]])
        pairs.append(dict(a=i, b=k, spans=spans))
    return covered, pairs, frequent


def witness_sites(bodies):
    for i, body in enumerate(bodies):
        for j, (n, s) in enumerate(body.lines):
            obtain = re.search(r"\bobtain\s+⟨(.+?)⟩\s*:=\s*(.*)", s)
            rcases = re.search(r"\brcases\s+(.+?)\s+with\s+⟨(.+?)⟩", s)
            if obtain:
                pattern, source = obtain.groups()
            elif rcases:
                source, pattern = rcases.groups()
            else:
                continue
            if not source and j+1 < len(body.lines):
                source = body.lines[j+1][1]
            head = PATH.search(source)
            names = set(WORD.findall(pattern)) - {"_", "rfl"}
            if not head or not names:
                continue
            for end, line in body.lines[j+1:j+9]:
                if re.search(r"\b(?:obtain|rcases)\b", line):
                    break
                term = re.search(r"\b(?:(?:exact|refine|return)\s+⟨|use\s+)(.*)", line)
                if term and names.intersection(WORD.findall(term[1])):
                    yield dict(body=i, start=n, end=end, producer=head[0])
                    break
