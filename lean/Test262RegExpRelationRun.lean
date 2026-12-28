import Test262RegExpRelationStep

/-! Each statement updates the original object, calls RegExp and
compares object identity. The original remains the sole binding even
when a distinct receiver was just allocated. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpRelation
open Objects
open StringFlags (Realm)
open RegExpMark (Edit assign Assigned assigned)

structure Probe where
  edit : Edit
  same : Bool
  deriving Repr, Lean.ToExpr

structure Program where
  form : Form
  statements : List Probe
  deriving Repr, Lean.ToExpr

def run (f : Form) (i : ObjectId) : Realm → List Probe → Option Realm
  | r,[] => some r
  | r,q :: qs => do
    let h ← assign i r.heap q.edit
    let (j,t) ← invoke f i {r with heap := h}
    if decide (i = j) = q.same then run f i t qs else none

inductive Ran (f : Form) (i : ObjectId) : Realm → List Probe → Realm → Prop where
  | done : Branded f i r → Ran f i r [] r
  | next {q : Probe} {r : Realm} : Assigned i r.heap q.edit h →
      Invoked f i {r with heap := h} j t → decide (i = j) = q.same →
      Ran f i t qs u → Ran f i r (q :: qs) u

theorem ran (known : Branded f i r) (ok : run f i r qs = some u) : Ran f i r qs u := by
  induction qs generalizing r with
  | nil => cases ok;exact .done known
  | cons q qs ih =>
    obtain ⟨h,assignedNow,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨j,t⟩,called,done⟩ := Assign.bind_some_iff.mp tail
    have seen := invoked (r := {r with heap := h}) known called
    dsimp only at done
    split at done
    next same => exact .next (assigned assignedNow) seen same (ih seen.retains done)
    next => cases done

theorem Ran.retains (ok : Ran f i r qs u) : Branded f i u := by
  induction ok with
  | done known => exact known
  | next _ _ _ _ ih => exact ih

def execute (p : Program) : Option Realm := do
  let (i,r) ← begin p.form
  run p.form i r p.statements

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ i r u, Began p.form i r ∧ Ran p.form i r p.statements u ∧ Branded p.form i u

theorem verified (ok : check p = true) : Verified p := by
  cases hit : execute p with
  | none => rw [check,hit] at ok;cases ok
  | some u =>
    obtain ⟨⟨i,r⟩,start,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨made,mark⟩ := began start
    have all := ran mark rest
    exact ⟨i,r,u,made,all,all.retains⟩

end JsProof.Test262.RegExpRelation
