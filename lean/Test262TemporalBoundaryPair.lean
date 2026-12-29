import Test262TemporalBoundaryLoop

/-!
Two journeys across a calendar boundary. For the return, the receiver
is the actual first day reached by the forward loop. The duration used
by the reverse call is negated before interpreting add or subtract.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)

def leg (p : Params) (sub : Bool) (v : DateValue) (d : Amount)
    (target : DateValue) : Option DateValue := do
  let a ← call p sub v (one sub false)
  let b ← call p sub a d
  guard (bound a b)
  let u ← seek p sub 32 b
  guard ((expected p target).ok p u)
  return u

def roundTrip (p : Params) (sub : Bool) (v : DateValue) (d : Amount) : Option DateValue := do
  let e ← call p sub v d
  let t ← leg p sub v d e
  leg p sub t d.negated v

def checkPair (p : Params) (sub : Bool) (d : Amount) (x : Start) :=
  match createDate p.system p.kind x.fields with
  | none => false
  | some v => (roundTrip p sub v d).isSome

structure Leg (p : Params) (sub : Bool) (v : DateValue) (d : Amount)
    (target u : DateValue) : Prop where
  reads : Valid p target
  calls : ∃ a b, Step p sub v (one sub false) a ∧ Step p sub a d b ∧
    Minimum a b ∧ Walk p sub b u
  observed : TemporalMerge.Observed (expected p target) p u
  first : u.place.day = 1
  valid : Valid p u

structure RoundTrip (p : Params) (sub : Bool) (v : DateValue) (d : Amount) : Prop where
  calls : ∃ e t u, Step p sub v d e ∧ Leg p sub v d e t ∧ Leg p sub t d.negated v u

variable {p : Params} {sub : Bool} {v e u : DateValue} {d : Amount} {x : Start}

theorem travel (start : Valid p v) (target : Valid p e) (ok : leg p sub v d e = some u) :
    Leg p sub v d e u := by
  unfold leg at ok
  obtain ⟨a,first,ok⟩ := Shift.unpack ok
  obtain ⟨b,next,ok⟩ := Shift.unpack ok
  obtain ⟨_,cmp,ok⟩ := Shift.unpack ok
  obtain ⟨t,path,ok⟩ := Shift.unpack ok
  obtain ⟨_,read,ok⟩ := Shift.unpack ok
  cases ok
  have h := called start first
  have i := called h.kept next
  have w := walk i.kept path
  exact ⟨target,⟨a,b,h,i,minimum (Shift.requireTrue cmp),w⟩,
    observed w.ends.1 (Shift.requireTrue read),w.ends.2,w.ends.1⟩

theorem complete (start : Valid p v) (ok : roundTrip p sub v d = some u) :
    RoundTrip p sub v d := by
  unfold roundTrip at ok
  obtain ⟨e,last,ok⟩ := Shift.unpack ok
  obtain ⟨t,forward,back⟩ := Shift.unpack ok
  have h := called start last
  have outward := travel start h.kept forward
  exact ⟨e,t,u,h,outward,travel outward.valid start back⟩

def Pair (p : Params) (sub : Bool) (d : Amount) (x : Start) : Prop :=
  ∀ v, createDate p.system p.kind x.fields = some v → RoundTrip p sub v d

theorem verifiedPair (ok : checkPair p sub d x) : Pair p sub d x := by
  intro v made
  unfold checkPair at ok
  rw [made] at ok
  change (roundTrip p sub v d).isSome = true at ok
  cases result : roundTrip p sub v d with
  | none => rw [result] at ok; contradiction
  | some u => exact complete (Shift.opening made) result

end JsProof.Test262.TemporalBoundary
