import JSourcePipelineSame

/-!
The comparison checks both source lists. A rejected export leaves the
answer absent, even if the two inputs happen to be the same string.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Pipeline
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
variable {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

inductive Verdict where
  | equivalent
  | different (argument : Flow.Val)

def decidePair (ps qs : List Package) :=
  if form ps = form qs then Verdict.equivalent else Verdict.different (probe ps qs)

def compare (left right : List String) : Option Verdict := do
  let ps ← Pipe.parse left
  let qs ← Pipe.parse right
  return decidePair ps qs

theorem parsed (l : Pipe.parse left = some ps) (r : Pipe.parse right = some qs) :
    compare left right = some (decidePair ps qs) := by
  rw [compare,l,r]
  rfl

theorem parse_none_iff (texts : List String) :
    Pipe.parse texts = none ↔ ∃ src ∈ texts, Param.accept src = none := by
  constructor
  · induction texts with
    | nil => intro h; cases h
    | cons text rest ih =>
      intro rejected
      cases h : Param.accept text with
      | none => exact ⟨text,.head _,h⟩
      | some cs =>
        let p : Package := ⟨text,cs,h⟩
        rw [Pipe.parse,(Pipe.read_iff text p).mpr rfl] at rejected
        cases tail : Pipe.parse rest with
        | none =>
          obtain ⟨src,mem,bad⟩ := ih tail
          exact ⟨src,.tail _ mem,bad⟩
        | some ps =>
          rw [tail] at rejected
          cases rejected
  · rintro ⟨src,mem,bad⟩
    exact Pipe.rejects mem bad

theorem none_iff (left right : List String) :
    compare left right = none ↔ ∃ src ∈ left ++ right, Param.accept src = none := by
  have rejected : compare left right = none ↔ Pipe.parse left = none ∨ Pipe.parse right = none := by
    unfold compare
    cases Pipe.parse left <;> cases Pipe.parse right <;> simp
  rw [rejected,parse_none_iff,parse_none_iff]
  constructor
  · rintro (⟨src,mem,bad⟩|⟨src,mem,bad⟩)
    · exact ⟨src,List.mem_append_left _ mem,bad⟩
    · exact ⟨src,List.mem_append_right _ mem,bad⟩
  · rintro ⟨src,mem,bad⟩
    rcases List.mem_append.mp mem with a|b
    · exact .inl ⟨src,a,bad⟩
    · exact .inr ⟨src,b,bad⟩

theorem comparison {v : Verdict} (h : compare left right = some v) :
    ∃ ps qs, Pipe.parse left = some ps ∧ Pipe.parse right = some qs ∧ decidePair ps qs = v := by
  cases l : Pipe.parse left with
  | none => rw [compare,l] at h; cases h
  | some ps =>
    cases r : Pipe.parse right with
    | none => rw [compare,l,r] at h; cases h
    | some qs => exact ⟨ps,qs,rfl,rfl,Option.some.inj ((parsed l r).symm.trans h)⟩

theorem equivalent_iff (cfg : Input) (left right : List String) :
    compare left right = some .equivalent ↔ Same cfg left right := by
  constructor
  · intro h
    obtain ⟨ps,qs,l,r,pair⟩ := comparison h
    apply (same_iff cfg l r).mpr
    unfold decidePair at pair
    split at pair
    · assumption
    · contradiction
  · intro same
    obtain ⟨ps,qs,l,r⟩ := same.accepted
    rw [parsed l r,decidePair,ite_eq_left ((same_iff cfg l r).mp same)]

theorem equivalent_flow (l : Pipe.parse left = some ps) (r : Pipe.parse right = some qs) :
    compare left right = some .equivalent ↔ SameFlow ps qs := by
  rw [parsed l r,Option.some.injEq,flow_iff,decidePair]
  split <;> simp_all

end JsProof.JSCert.Source.Pipeline

#print axioms JsProof.JSCert.Source.Pipeline.parsed
#print axioms JsProof.JSCert.Source.Pipeline.parse_none_iff
#print axioms JsProof.JSCert.Source.Pipeline.none_iff
#print axioms JsProof.JSCert.Source.Pipeline.comparison
#print axioms JsProof.JSCert.Source.Pipeline.equivalent_iff
#print axioms JsProof.JSCert.Source.Pipeline.equivalent_flow
