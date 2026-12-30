import ObjectIntlTagBaseNames
import ObjectIntlTagBaseRegion

/-!
The first callback reads a data property and validates a normalized
spelling. The second allocates a singleton, gets the result array, reads
length then index zero, and only then looks up the expected spelling.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TagBase
open Values (Text)
open Options (ascii)
open Locales (text)
open ArrayCallback.Dense (base)
open ArrayCallback.Dense.Effects (args Keeps)
open TagAlias (singleton Invoked)
open Enumerate (Visible Fields)

/-- Restrict helper fixed points to the stable, ordered extension forms.
No Unicode block in this fragment contains two keyword records. -/
def referenceTail (s : Text) :=
  let xs := (TagOrder.prepare s).2
  let one := [ascii "u",ascii "attr"]
  decide (xs = [] ∨ xs = one ∨ xs = one ++ [ascii "co",ascii "search"] ∨
    xs = ["u","nu","latn"].map ascii ∨ xs = ["u","ca","gregory"].map ascii ∨
    xs = ["t","ca","u","ca","x","t","u"].map ascii)

def reference (s : Text) := referenceTail s && decide (normalized s = some s)
def resolver (s : Text) := (normalized s).map TagAlias.Verdict.name

def positive (x : Text × Text) :=
  reference x.2 && decide (normalized x.1 = some x.2)

structure Matched (s t : Text) : Prop where
  stable : referenceTail t = true
  helper : Normal t t
  current : Normal s t
  method : Invoked resolver s (.name t)
  returned : TagOrder.ListResult t

theorem matched {s t} (ok : positive (s,t) = true) : Matched s t := by
  change (reference t && decide (normalized s = some t)) = true at ok
  rw [reference,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  have got := normal ok.2
  exact ⟨ok.1.1,normal ok.1.2,got,TagAlias.invoked got.valid (by rw [resolver,ok.2];rfl),TagOrder.one _⟩

variable {S : Type} {h : Heap S} {i : Nat} {o : Object} {key actual : Text}

def inspect (call : Calls S) (i : Nat) (h : Heap S) (req : ArrayCallback.Invocation) :
    Option (Outcome S Value) := do
  let .primitive (.text key)::_ := req.args | none
  let (.normal (.primitive (.text found)),t) ← (base call).get h i (.string key) | none
  guard (reference found)
  return (.normal .undef,t)

def compare (call : Calls S) (ops : Strings.Ops S) (p q i : Nat)
    (h : Heap S) (req : ArrayCallback.Invocation) : Option (Outcome S Value) := do
  let .primitive (.text key)::_ := req.args | none
  let (.normal (.object result),t) ← TagAlias.invoke resolver call ops h p q key | none
  let (.normal length,u) ← (base call).get t result Assign.lengthKey | none
  guard (length = ArrayCallback.indexValue 1)
  let (.normal found,v) ← (base call).get u result (Assign.indexKey 0) | none
  let (.normal expected,w) ← (base call).get v i (.string key) | none
  guard (found = expected)
  return (.normal .undef,w)

theorem inspect_one (call : Calls S) (j fn k : Nat) (node : h.node i = some o)
    (own : o.own (.string key) = some (.fresh (text actual))) (ok : reference actual = true) :
    inspect call i h (args j fn k (text key)) = some (.normal .undef,h) := by
  have read := (ArrayCallback.Dense.data call node own).2
  rw [inspect];dsimp only [args,text]
  rw [read]
  change (guard (reference actual = true) : Option Unit).bind _ = _
  rw [show guard (reference actual = true) = some () from ite_eq_left ok];rfl

def ended (p : Nat) (h : Heap S) (s t : Text) :=
  (Canonical.normal p (singleton p h s) [t]).2

theorem saved (p : Nat) (h : Heap S) (s t : Text) : Keeps h (ended p h s t) :=
  fun node => Heap.allocate_preserves (Heap.allocate_preserves node _) _

set_option exponentiation.threshold 4096 in
theorem compare_one (call : Calls S) (ops : Strings.Ops S) (j fn k p q : Nat)
    (node : h.node i = some o) (own : o.own (.string key) = some (.fresh (text actual)))
    (m : Matched key actual) :
    compare call ops p q i h (args j fn k (text key)) =
      some (.normal .undef,ended p h key actual) := by
  let u := singleton p h key
  let t := ended p h key actual
  have first : TagAlias.invoke resolver call ops h p q key = some (.normal (.object u.nodes.length),t) :=
    (m.method call ops h p q).1
  have length : (base call).get t u.nodes.length Assign.lengthKey =
      some (.normal (ArrayCallback.indexValue 1),t) :=
    get_iff.mp ((m.returned.created u p).length call)
  have entry : (base call).get t u.nodes.length (Assign.indexKey 0) =
      some (.normal (text actual),t) := get_iff.mp (m.returned.index u p call)
  have read := (ArrayCallback.Dense.data call (saved p h key actual node) own).2
  rw [compare];dsimp only [args,text]
  rw [first]
  change ((base call).get t u.nodes.length Assign.lengthKey).bind _ = _
  rw [length]
  change ((base call).get t u.nodes.length (Assign.indexKey 0)).bind _ = _
  rw [entry]
  change ((base call).get t i (.string key)).bind _ = _
  rw [read]
  change (guard (text actual = text actual) : Option Unit).bind _ = _
  rw [show guard (text actual = text actual) = some () from ite_eq_left rfl];rfl

end JsProof.Objects.Intl.TagBase
