import Test262IteratorArrayResultRealm

/-! The postcondition ties the asserted length and all observed shifts
to the fresh output object. If there is no loop, the assertion does not
observe any values individually. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorArrayResult
open Objects Values Iteration
open GeneratorMeta (guarded)
open IteratorRealmResult (items collect collected Collected)
open IteratorTrace (Memory)

structure Program where
  input : List Nat
  before : Option Bool
  after : Bool
  size : Nat
  comparison : Option (List Nat)
  deriving Repr, Lean.ToExpr

def runLoop (h : Memory) (a : ObjectId) (fuel : Nat) : Option (List Nat) → Bool
  | none => true
  | some xs => (compareItems h a (items xs) fuel).isSome

def Observed (h : Memory) (a : ObjectId) : Option (List Nat) → Prop
  | none => True
  | some xs => Compared h a (items xs)

theorem observed {h a n ys} (ok : runLoop h a n ys = true) : Observed h a ys := by
  cases ys with
  | none => trivial
  | some xs =>
    rw [runLoop] at ok
    cases e : compareItems h a (items xs) n <;> rw [e] at ok
    · cases ok
    · exact compared e

def execute (p : Program) : Option Bool := do
  let (i,t) ← IteratorRealms.values initial (items p.input)
  guard (inspectArray t false p.before)
  let (a,u) ← collect .main t i (items p.input)
  guard (inspectArray u true (some p.after))
  let v ← Indexed.read u a Assign.lengthKey
  guard (decide (v = Indexed.number p.size))
  return runLoop u a (p.input.length+1) p.comparison

def check (p : Program) := decide (execute p = some true)

def Verified (p : Program) := ∃ i t a u,
  IteratorRealms.Source initial (items p.input) i t ∧ Inspected t i p.before ∧
  Collected .main t i (items p.input) a u ∧ Inspected u a (some p.after) ∧
  Shift.Read u a Assign.lengthKey (Indexed.number p.size) ∧ Observed u a p.comparison

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  have ran : execute p = some true := of_decide_eq_true ok
  unfold execute at ran
  obtain ⟨⟨i,t⟩,got,rest⟩ := Assign.bind_some_iff.mp ran
  obtain ⟨_,early,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨a,u⟩,made,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,late,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,size,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,eq,done⟩ := Assign.bind_some_iff.mp rest
  rw [of_decide_eq_true (guarded eq)] at size
  have src := IteratorRealms.source got
  have out := collected made
  exact ⟨i,t,a,u,src,inspected (.values src) (guarded early),
    out,inspected (.collected out) (guarded late),Indexed.get_data size,
    observed (Option.some.inj done)⟩

end JsProof.Test262.IteratorArrayResult
