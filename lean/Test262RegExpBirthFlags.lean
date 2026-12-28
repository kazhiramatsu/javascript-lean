import Test262RegExpBirthCreate
import Test262RegExpModifierTest

/-! The literal's mode bits belong to the pattern. Each property
read re-resolves the binding and follows the prototype accessor to
the original flags, even when a local modifier changes the matcher. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBirth
open Objects
open RegExpFlags (Flag)
open RegExpMatch (Lookup)
open RegExpIterator (globalId)
open PrimitiveHome (key)

def lookup (name : String) (i : ObjectId) : Lookup := ⟨globalId,key name,.object i⟩

structure Probe where
  property : Flag
  expected : Bool
  deriving Lean.ToExpr

def probe (name : String) (v : Frame) (q : Probe) :=
  let h := v.realm.heap
  (lookup name v.id).check h && decide
    (search h v.id q.property.key 3 = some (some (RegExpModifier.accessor q.property)) ∧
     v.parsed.flags.contains q.property.unit = q.expected)

structure Read (b : Binding) (v : Frame) (q : Probe) : Prop where
  variableRead : (lookup b.name v.id).Read v.realm.heap
  original : b.source.x.code.contains q.property.unit = q.expected
  value : Get (StringFlags.getter v.realm.scope) v.realm.heap v.id q.property.key
    (.object v.id) 3 (.normal (.primitive (.flag q.expected)),v.realm.heap)

theorem read (made : Created r b v) (ok : probe b.name v q = true) : Read b v q := by
  obtain ⟨bound,hit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨target,answer⟩ := of_decide_eq_true hit
  have flag := StringFlags.flag made.slot q.property (search_iff.mpr target)
  rw [answer] at flag
  exact ⟨Lookup.read bound,by rw [← made.flags,answer],flag⟩

inductive Reads (b : Binding) (v : Frame) : List Probe → Prop
  | done : Reads b v []
  | next : Read b v q → Reads b v qs → Reads b v (q :: qs)

theorem reads (made : Created r b v) (ok : qs.all (probe b.name v) = true) :
    Reads b v qs := by
  induction qs with
  | nil => exact .done
  | cons q qs ih =>
    rw [List.all_cons] at ok
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .next (read made one) (ih rest)

theorem consistent (a : Read b v q) (d : Read b v k) (same : q.property = k.property) :
    q.expected = k.expected := by
  rw [← a.original,← d.original,same]

end JsProof.Test262.RegExpBirth
