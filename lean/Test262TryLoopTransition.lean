import Test262ThrowValueLaws

/-!
A structured loop over generic TryFlow completion values. A successful continue reaches the update expression, whereas an uncaught throw, return or break bypasses it. The first do iteration skips the test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryLoop
open TryFlow (Action Outcome)
open GeneratorMeta (unpack repack)

variable {S V : Type}

structure Loop (S V : Type) where
  test : S → Option Bool
  body : Action S V
  update : S → Option S

inductive Next (S V : Type) where
  | done (out : Outcome S V)
  | more (value : V) (state : S)

def carry (prior : V) : TryFlow.Result V → Option V
  | .normal v | .next none v => some (v.getD prior)
  | _ => none

def discharge (prior : V) : TryFlow.Result V → TryFlow.Result V
  | .stop none v => .normal (some (v.getD prior))
  | e => e.fill prior

def Loop.condition (m : Loop S V) (pre : Bool) (s : S) :=
  if pre then m.test s else some true

def Loop.step (m : Loop S V) (pre : Bool) (prior : V) (s : S) : Option (Next S V) := do
  let enter ← m.condition pre s
  if enter then
    let (e,t) ← m.body s
    match carry prior e with
    | none => pure (.done (discharge prior e,t))
    | some value => pure (.more value (← m.update t))
  else pure (.done (.normal (some prior),s))

inductive Step (m : Loop S V) (pre : Bool) (v : V) (s : S) : Next S V → Prop where
  | stopped : m.condition pre s = some false → Step m pre v s (.done (.normal (some v),s))
  | exit : m.condition pre s = some true → m.body s = some (e,t) → carry v e = none →
      Step m pre v s (.done (discharge v e,t))
  | more : m.condition pre s = some true → m.body s = some (e,t) → carry v e = some x →
      m.update t = some w → Step m pre v s (.more x w)

variable {m : Loop S V} {pre : Bool} {v : V} {s t : S} {p : Next S V}

theorem step_iff : m.step pre v s = some p ↔ Step m pre v s p := by
  constructor
  · intro h
    obtain ⟨b,cond,h⟩ := unpack h
    cases b with
    | false => cases h;exact .stopped cond
    | true =>
      obtain ⟨⟨e,t⟩,body,h⟩ := unpack h
      dsimp only at h
      cases x : carry v e with
      | none => rw [x] at h;cases h;exact .exit cond body x
      | some a =>
        rw [x] at h
        obtain ⟨_,update,h⟩ := unpack h
        cases h
        exact .more cond body x update
  · intro h
    cases h with
    | stopped c => exact repack c rfl
    | exit c b x =>
      refine repack c ?_
      refine repack b ?_
      dsimp only
      rw [x];rfl
    | more c b x update =>
      refine repack c ?_
      refine repack b ?_
      dsimp only
      rw [x]
      exact repack update rfl

theorem break_skips (test : m.condition pre s = some true)
    (hit : m.body s = some (.stop none slot,t)) :
    Step m pre v s (.done (.normal (some (slot.getD v)),t)) :=
  .exit test hit rfl

theorem continue_updates (test : m.condition pre s = some true)
    (hit : m.body s = some (.next none slot,t)) (effect : m.update t = some w) :
    Step m pre v s (.more (slot.getD v) w) :=
  .more test hit rfl effect

theorem throw_skips (test : m.condition pre s = some true)
    (hit : m.body s = some (.thrown x,t)) :
    Step m pre v s (.done (.thrown x,t)) :=
  .exit test hit rfl

end JsProof.Test262.TryLoop
