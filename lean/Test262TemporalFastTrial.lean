import Test262TemporalFastBindings

/-!
A callback may use a named comparison operand or construct its own receiver.
Read the helper parameter from the slot-bearing object and keep the result
independent of the expected assertion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFast
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Fast
open TemporalInvalid (Site Realm Live Ready)
open TemporalText (Expect)
open GeneratorMeta (key V ascii)

inductive Task where
  | copy
  | compare (first : Bool) (name : String)
  | member (input : Input)
  deriving Lean.ToExpr, Repr

structure Trial where
  helper : Helper
  task : Task
  expected : Assertion
  deriving Lean.ToExpr, Repr

structure Program where
  site : Site
  outside : Scope
  calls : List Trial
  deriving Lean.ToExpr, Repr

def first : Task → Bool
  | .compare v _ => v
  | _ => false

def operand (s : Site) (xs : Scope) : Task → Option (Option Payload)
  | .copy => if s.op = .fromString then some none else none
  | .compare _ k => do
    guard (s.op = .compare)
    let a ← find k xs
    guard (a.family = s.family)
    return some (← a.evaluate)
  | .member a => do
    guard (s.op = .equals ∨ s.op = .since ∨ s.op = .until)
    guard (a.family = s.family)
    return some (← a.evaluate)

def trial (s : Site) (xs : Scope) (c : Trial) := Id.run do
  let some v := c.helper.give s.family | return false
  let some peer := operand s xs c.task | return false
  let some result := compute s.op (first c.task) v.argument peer | return false
  return result.valid && accepts result c.expected

def check (p : Program) :=
  installed p.site.family p.outside && !p.calls.isEmpty && p.calls.all (trial p.site p.outside)

structure Good (s : Site) (xs : Scope) (c : Trial) (v : Gift)
    (peer : Option Payload) (out : ISO.Result) : Prop where
  ready : Given c.helper s.family v
  input : operand s xs c.task = some peer
  result : Computed (first c.task) v.argument s.op peer out
  valid : out.valid = true
  observed : accepts out c.expected = true

theorem good {s xs c} (ok : trial s xs c = true) : ∃ v peer out, Good s xs c v peer out := by
  unfold trial at ok
  cases src : c.helper.give s.family with
  | none => rw [src] at ok; cases ok
  | some v =>
    rw [src] at ok
    cases arg : operand s xs c.task with
    | none => rw [arg] at ok; cases ok
    | some y =>
      rw [arg] at ok
      dsimp only at ok
      cases result : compute s.op (first c.task) v.argument y with
      | none => rw [result] at ok; cases ok
      | some out =>
        rw [result] at ok
        obtain ⟨valid,obs⟩ := Bool.and_eq_true_iff.mp ok
        exact ⟨_,_,_,given src,arg,computed result,valid,obs⟩

end JsProof.Test262.TemporalFast
