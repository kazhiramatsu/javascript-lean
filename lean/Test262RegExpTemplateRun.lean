import Test262RegExpTemplateStep

/-! Each template in a batch sees the same RegExp object and the
lastIndex left by the preceding replacement. A fresh flag iteration
allocates a different object. Assertion strings are observations only. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTemplate
open Objects
open Values (Text)
open StringScripts (World)

structure Row where
  call : Call
  expected : Text
  deriving Lean.ToExpr

structure Batch where
  flags : List Text
  rows : List Row
  deriving Lean.ToExpr

structure Program where
  source : Text
  batches : List Batch
  deriving Lean.ToExpr

def assertions : List Row → Body
  | [],_,h => some h
  | r :: rs,x,h => do
    let (s,t) ← invoke r.call x h
    if s = r.expected then assertions rs x t else none

inductive Checked : List Row → Frame → World → World → Prop where
  | nil : Checked [] x h h
  | cons : Called r.call x h r.expected t → Checked rs x t u → Checked (r :: rs) x h u

theorem checked (ok : assertions rs x h = some t) : Checked rs x h t := by
  induction rs generalizing h with
  | nil => cases ok;exact .nil
  | cons r rs ih =>
    rw [assertions] at ok
    obtain ⟨⟨s,v⟩,ran,last⟩ := Assign.bind_some_iff.mp ok
    dsimp only at last
    split at last
    next same => subst s;exact .cons (called ran) (ih last)
    next => cases last

def execute (s : Text) : List Batch → World → Option World
  | [],h => some h
  | b :: bs,h => do
    let t ← loop s b.flags (assertions b.rows) h
    execute s bs t

inductive Executed (s : Text) : List Batch → World → World → Prop where
  | nil : Executed s [] h h
  | cons : Looped s b.flags (Checked b.rows) h t →
      Executed s bs t u → Executed s (b :: bs) h u

theorem executed (ok : execute s bs h = some t) : Executed s bs h t := by
  induction bs generalizing h with
  | nil => cases ok;exact .nil
  | cons b bs ih =>
    rw [execute] at ok
    obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (looped checked first) (ih rest)

def check (p : Program) := (execute p.source p.batches initial).isSome
def Verified (p : Program) := ∃ t, Executed p.source p.batches initial t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : execute p.source p.batches initial with
  | none => rw [hit] at ok;cases ok
  | some t => exact ⟨t,executed hit⟩

end JsProof.Test262.RegExpTemplate

