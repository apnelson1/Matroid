import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from .locations import build_plugin, match_shapes, replay, smallest_spans
from .ranking import composition_score, rank_groups, read_steps
from .source_scan import scan_pairs, tactic_bodies, witness_sites


ROOT = Path(__file__).resolve().parents[2]
CONTROL = """import Mathlib.Tactic.Use
import Mathlib.Data.Set.Defs

theorem usingUse {α : Type} (p q : α → Prop) (w : α) (a : p w) (b : q w) :
    ∃ x, p x ∧ q x := by
  use w

theorem usingRefine {β : Type} (u v : β → Prop) (point : β) (hu : u point) (hv : v point) :
    ∃ y, u y ∧ v y := by
  refine ⟨point, ?_⟩
  constructor <;> assumption

theorem differentConclusion {α : Type} (p q : α → Prop) (w : α) (a : p w) (b : q w) :
    ∃ x, q x ∧ p x := ⟨w, b, a⟩

theorem keepWitness {α : Type} (p q : α → Prop) (w : α) (a : p w) (_b : q w) :
    ∃ x, p x := ⟨w, a⟩

theorem twice {p q r : Prop} (a : p) (b : q) (c : r) :
    (p ∧ q ∧ r) ∧ (p ∧ q ∧ r) :=
  ⟨And.intro a (And.intro b c), And.intro a (And.intro b c)⟩

theorem piped {u v w : Prop} (hu : u) (hv : v) (hw : w) : u ∧ v ∧ w :=
  And.intro hu <| And.intro hv hw

theorem shadowed {p : Prop} (h : p) : ∀ h : p, p ∧ p ∧ p :=
  fun h => And.intro h (And.intro h h)

theorem collision {p q : Prop} :
    (p → p ∧ p ∧ p) ∧ (q → True → q ∧ q ∧ q) :=
  ⟨fun a => And.intro a (And.intro a a), fun a _ => And.intro a (And.intro a a)⟩

theorem unresolved {p : Prop} (a : p) :
    (p ∧ p ∧ p) ∧ (True → p ∧ p ∧ p) :=
  ⟨And.intro a (And.intro a a), fun _ => And.intro a (And.intro a a)⟩

theorem ownerCheck {p : Prop} (h : p) : p ∧ p ∧ p := And.intro h (And.intro h h)

def RankWitness (p : Nat → Prop) : Prop := ∃ n, p n ∧ p n
theorem packNamed (p : Nat → Prop) (n : Nat) (h : p n) : RankWitness p := ⟨n, h, h⟩
theorem packPlain (p : Nat → Prop) (n : Nat) (h : p n) : ∃ n, p n ∧ p n := ⟨n, h, h⟩
theorem unpackNamed (p : Nat → Prop) (h : RankWitness p) : ∃ n, p n := by
  obtain ⟨n,hn,_⟩ := h
  exact ⟨n,hn⟩
theorem packImage (f : Nat → Nat) (s : Set Nat) (n : Nat) (h : n ∈ s) :
    f n ∈ Set.image f s := ⟨n, h, rfl⟩
"""


class ProofMapTest(unittest.TestCase):
    def test_score_counts_distinct_declarations(self):
        names = ['prefix', 'dot', 'twice', 'generated', 'ambiguous']
        decls = [dict(file=0, name=n) for n in names]
        lines = ['Eq.symm h', 'h.symm', 'h.symm', 'simp', 'h.symm']
        events = {}
        sites = []
        for i, name in enumerate(names):
            span = [i+1, 0, i+1, len(lines[i]), 'expression']
            token = (i+1, 2 if i in (1, 2, 4) else 0, i+1, 7 if i == 0 else len(lines[i]))
            events[name] = [(token, 'rule', 'Eq.symm', 'Eq.symm')]
            sites.append([i, [] if i == 4 else [span]*(2 if i == 2 else 1), 1, [],
                          [span] if i == 4 else [], None])
        group = dict(size=5, term='(Eq.symm #1)', rules=['Eq.symm'], sites=sites)
        rank_groups([group], decls, [dict(source=lines)], {0: events})
        self.assertEqual(group['rankSteps'], {'Eq.symm': 3})
        self.assertEqual(group['stepScore'], 2)
        self.assertEqual(group['score'], 0)
        rank_groups([group], decls, [dict(source=lines)], {})
        self.assertEqual(group['score'], 0)
        self.assertTrue(all(len(s) == 6 for s in sites))

    def test_pairs_require_shared_span_and_distinct_declarations(self):
        pack = 'Construct Set.image via Exists.intro'
        def site(steps):
            return [None] * 6 + [steps]
        together = site({'A': [0, 1], 'B': [0, 1], pack: [2]})
        apart = site({'A': [0], 'B': [1], pack: [2]})
        self.assertEqual(composition_score([together, together, apart]), [([pack], 3)])
        self.assertEqual(composition_score([together, together, together, apart]),
                         [([pack], 4), (['A', 'B'], 3)])

    def test_witness_requires_reuse(self):
        text = """lemma a := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx⟩
lemma b := by
  obtain ⟨x, hx⟩ := h
  exact ⟨y, hy⟩
"""
        bodies = list(tactic_bodies(0, text))
        self.assertEqual([(s['start'], s['end']) for s in witness_sites(bodies)], [(2, 3)])

    def test_collision_with_incomplete_or_different_keys(self):
        members = {'published': {'p'}, 'unshared': {'q'}}
        self.assertEqual(match_shapes(members, 'p'), (['published'], True))
        self.assertEqual(match_shapes(members, 'q'), (['unshared'], True))
        for detail in [None, 'changed']:
            self.assertEqual(match_shapes(members, detail), (list(members), False))
        for competitor in [{'p'}, {None}]:
            self.assertEqual(match_shapes({**members, 'unshared': competitor}, 'p'),
                             (list(members), False))

    def test_renamed_and_regolfed_proofs(self):
        bodies = list(tactic_bodies(0, CONTROL))
        self.assertFalse(scan_pairs(bodies, [dict(tree='control')])[1])
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)
            (path / 'Control.lean').write_text(CONTROL)
            self.run_lean(['lake', 'env', 'lean', '-R', d, '-o', str(path/'Control.olean'),
                           str(path/'Control.lean')])
            declarations = ['usingUse', 'usingRefine', 'differentConclusion', 'keepWitness', 'twice', 'piped',
                            'shadowed', 'collision', 'unresolved', 'ownerCheck']
            (path/'Other.lean').write_text(
                'theorem nested {p : Prop} (h : p) : p ∧ p ∧ p := ⟨h, h, h⟩\n'
                'theorem ownerCheck {p : Prop} (h : p) : p ∧ p ∧ p := nested h')
            self.run_lean(['lake', 'env', 'lean', '-R', d, '-o', str(path/'Other.olean'),
                           str(path/'Other.lean')])
            request = path/'request.json'
            request.write_text(json.dumps([dict(moduleName='Control', declarations=declarations),
                                           dict(moduleName='Other', declarations=['ownerCheck'])]))
            env = os.environ.copy()
            env['LEAN_PATH'] = d + os.pathsep + self.run_lean(
                ['lake', 'env', 'printenv', 'LEAN_PATH']).strip()
            rows = self.run_lean(['lean', '--run', str(Path(__file__).with_name('ProofTerms.lean')),
                                  str(request)], env)
            rows = [r for r in map(json.loads, rows.splitlines()) if isinstance(r, dict)]
            owners = {r['module']: {key for (key, _), _ in r['shapes']}
                      for r in rows if r['name'] == 'ownerCheck'}
            self.assertNotEqual(owners['Control'], owners['Other'])
            found = {r['name']: r for r in rows if r['module'] == 'Control'}
            def shapes(name):
                return {key for (key, _), _ in found[name]['shapes'] if 'Exists.intro' in key}
            self.assertTrue(shapes('usingUse') & shapes('usingRefine'))
            self.assertFalse(shapes('usingUse') & shapes('differentConclusion'))
            uses = {(s, t, how) for s, row in found.items() for _, t, how, _ in row['uses']}
            self.assertTrue(any({s, t} == {'usingUse', 'usingRefine'} and how == 'direct'
                                for s, t, how in uses))
            self.assertIn(('usingUse', 'keepWitness', 'Exists.imp And.left'), uses)
            self.assertFalse(any('differentConclusion' in (s, t) and how == 'direct'
                                 for s, t, how in uses))

            members = {}
            for name, row in found.items():
                members[name] = {}
                for (shape, (anchor, detail)), _ in row['shapes']:
                    members[name].setdefault(anchor, {}).setdefault(shape, set()).add(detail)
            targets = {name: [(anchor, len(shapes) > 1) for anchor, shapes in keys.items()]
                       for name, keys in members.items()}
            plugin = build_plugin(path, ROOT)
            spans = replay(ROOT, env, plugin, path/'spans.jsonl', 'Control',
                           path/'Control.lean', targets, ['packNamed', 'packPlain', 'packImage', 'unpackNamed'])
            steps = read_steps(path/'spans.steps')
            def labels(name):
                return {r[1:] for r in steps.get(name, [])}
            self.assertIn(('construct', 'RankWitness', 'Exists.intro'), labels('packNamed'))
            self.assertFalse(any(kind == 'construct' for kind, _, _ in labels('packPlain')))
            self.assertIn(('construct', 'Set.image', 'Exists.intro'), labels('packImage'))
            self.assertIn(('unpack', 'RankWitness', 'Exists'), labels('unpackNamed'))
            def locations(name, shape, confirmed=True):
                hits = []
                for (n, anchor, detail), ranges in spans.items():
                    if n == name:
                        compatible, resolved = match_shapes(members[n][anchor], detail)
                        if resolved == confirmed and shape in compatible:
                            hits.extend(ranges)
                return smallest_spans(hits)
            shared, = shapes('usingUse') & shapes('usingRefine')
            def excerpts(name, shape, confirmed=True):
                lines = CONTROL.splitlines()
                hits = []
                for a, start, b, end, kind in locations(name, shape, confirmed):
                    snippet = '\n'.join(lines[a-1:b])
                    hits.append((kind, snippet[start:len(snippet)-len(lines[b-1])+end]))
                return hits
            self.assertEqual(excerpts('usingUse', shared), [('tactic', 'use w')])
            self.assertTrue(any('refine' in snippet and 'constructor' in snippet
                                for _, snippet in excerpts('usingRefine', shared)))
            repeated = '(And.intro #2 (And.intro #1 #0))'
            for name, prop in [('twice', 'p ∧ q ∧ r'), ('piped', 'u ∧ v ∧ w')]:
                rules, actual = dict(found[name]['examples'])[repeated]
                self.assertEqual(rules, ['And.intro', 'And.intro'])
                self.assertEqual(actual, prop)
            self.assertEqual(excerpts('twice', repeated),
                             [('expression', 'And.intro a (And.intro b c)')] * 2)
            self.assertEqual(excerpts('piped', repeated), [('expression', 'And.intro hu <| And.intro hv hw')])
            self.assertEqual([count for (key, _), (_, (_, count)) in found['twice']['shapes']
                              if key == repeated], [2])

            for index in (0, 1):
                shape = f'(And.intro #{index} (And.intro #{index} #{index}))'
                exact = locations('collision', shape)
                self.assertEqual(len(exact), 1)
                line = CONTROL.splitlines()[exact[0][0]-1]
                expression = 'And.intro a (And.intro a a)'
                expected = line.rindex(expression) if index else line.index(expression)
                self.assertEqual(exact[0][1], expected)
                self.assertFalse(locations('unresolved', shape))
                self.assertEqual(len(locations('unresolved', shape, confirmed=False)), 2)
            self.assertEqual(excerpts('shadowed', '(And.intro #0 (And.intro #0 #0))'),
                             [('expression', 'And.intro h (And.intro h h)')])

    def run_lean(self, args, env=None):
        result = subprocess.run(args, cwd=ROOT, env=env, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return result.stdout
