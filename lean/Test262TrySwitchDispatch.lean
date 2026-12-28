import Test262TrySwitchSelect

/-!
Fall-through starts with the first matched selector or the default suffix. No further selectors execute. A missing clause value inherits the preceding value. Unlabelled break is consumed at the switch boundary. Other abrupt completions propagate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CaseBlock
open GeneratorMeta (unpack repack)
open TryFlow (Action Outcome)
open TryLoop (discharge)

variable {S A B V : Type}

def fall (body : B → Action S V) :
    List (Clause A B) → V → Action S V
  | [],prior,s => some (.normal (some prior),s)
  | (_,b)::cs,prior,s => do
    let (r,t) ← body b s
    match r with
    | .normal slot => fall body cs (slot.getD prior) t
    | other => pure (discharge prior other,t)

inductive Falls (body : B → Action S V) :
    List (Clause A B) → V → S → Outcome S V → Prop where
  | complete : Falls body [] prior s (.normal (some prior),s)
  | forward : body b s = some (.normal slot,t) → Falls body cs (slot.getD prior) t out →
      Falls body ((a,b)::cs) prior s out
  | abrupt : body b s = some (r,t) → r.normalExit = false →
      Falls body ((a,b)::cs) prior s (discharge prior r,t)

def run (undef : V) (eval : Selector S A V) (body : B → Action S V)
    (cases : List (Clause A B)) : Action S V := fun s => do
  let (choice,t) ← select eval cases [] s
  match choice with
  | .error x => pure (.thrown x,t)
  | .ok picked => fall body picked undef t

inductive Execution (undef : V) (eval : Selector S A V) (body : B → Action S V)
    (cs : List (Clause A B)) (s : S) : Outcome S V → Prop where
  | failed : Selected eval cs [] s (.error x,t) → Execution undef eval body cs s (.thrown x,t)
  | start : Selected eval cs [] s (.ok picked,t) → Falls body picked undef t out →
      Execution undef eval body cs s out

variable {body : B → Action S V} {eval : Selector S A V}
  {cs : List (Clause A B)} {s t : S} {out : Outcome S V} {prior undef : V}

theorem falls_iff : fall body cs prior s = some out ↔ Falls body cs prior s out := by
  constructor
  · induction cs generalizing s prior with
    | nil => intro hit;cases hit;exact .complete
    | cons c cs ih =>
      obtain ⟨a,b⟩ := c
      intro ok
      rw [fall] at ok
      obtain ⟨⟨r,u⟩,hit,ok⟩ := unpack ok
      cases r with
      | normal slot => exact .forward hit (ih ok)
      | _ => cases ok;exact .abrupt hit rfl
  · intro h
    induction h with
    | complete => rfl
    | forward hit _ ih => rw [fall,hit];exact ih
    | abrupt hit bad =>
      rw [fall,hit]
      rename_i r _ _ _ _
      cases r <;> first | rfl | cases bad

theorem run_iff : run undef eval body cs s = some out ↔ Execution undef eval body cs s out := by
  constructor
  · intro ok
    obtain ⟨⟨decision,t⟩,hit,ok⟩ := unpack ok
    cases decision with
    | error => cases ok;exact .failed (selected_iff.mp hit)
    | ok picked => exact .start (selected_iff.mp hit) (falls_iff.mp ok)
  · intro h
    cases h with
    | failed hit => exact repack (selected_iff.mpr hit) rfl
    | start hit ran => exact repack (selected_iff.mpr hit) (falls_iff.mpr ran)

theorem Execution.unique {other} (one : Execution undef eval body cs s out)
    (two : Execution undef eval body cs s other) : out = other :=
  Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))

theorem no_later_selectors {a b slot}
    (yes : eval a s = some (.ok true,t)) {u} (quit : body b t = some (.stop none slot,u)) :
    Execution undef eval body ((some a,b)::cs) s (.normal (some (slot.getD undef)),u) :=
  .start (.matched yes) (.abrupt quit rfl)

theorem throw_first {a b v} (failed : eval a s = some (.error v,t)) :
    Execution undef eval body ((some a,b)::cs) s (.thrown v,t) :=
  .failed (.thrown failed)

theorem carry_empty {a b} (ok : body b s = some (.normal none,t))
    (next : Falls body cs prior t out) :
    Falls body ((a,b)::cs) prior s out :=
  .forward ok next

end JsProof.Test262.CaseBlock
