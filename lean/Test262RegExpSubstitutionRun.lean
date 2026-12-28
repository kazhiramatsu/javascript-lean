import ObjectRegExpRender
import Test262RegExpMatches

/-! Direct replacement scripts. Numbered capture values come from
the matcher or the ordinary object returned by exec. The evaluator
rejects a result whose capture count exceeds the configured budget.
Without a primitive wrapper supplied, primitive named groups cannot
yield a successful template replacement. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSubstitution
open Objects
open StringScripts (State World)
open StringCast (Registry Fields)
open RegExpProtocol (Target Operand Expected Slot begin Began began prepare Prepared prepared
  Evaluated evaluated inspect Observed observed)

def budget := 512

def applyCall (ops : Objects.RegExpMatches.Ops State) :=
  RegExpReplace.run ops (RegExpReplace.render ops.exec RegExpReplace.unboxed budget)

def Applied (ops : Objects.RegExpMatches.Ops State) :=
  RegExpReplace.Executed ops (RegExpReplace.render ops.exec RegExpReplace.unboxed budget)

theorem applied_iff : applyCall ops h receiver arg replacement = some out ↔
    Applied ops h receiver arg replacement out := RegExpReplace.run_iff

structure Row where
  target : Target
  arg : Operand
  replacement : Operand
  expected : Expected
  deriving Lean.ToExpr

structure Program where
  localFields : Option Fields
  rows : List Row
  deriving Lean.ToExpr

def step (slot : Slot) (ms : Registry) (h : World) (r : Row) :
    Option World := do
  let (src,v,t) ← prepare .replace slot h r.target
  let arg ← Operand.eval t slot r.arg
  let replacement ← Operand.eval t slot r.replacement
  let out ← applyCall (RegExpMatches.ops src ms) t v arg replacement
  inspect r.expected out

def Step (slot : Slot) (ms : Registry) (h : World)
    (r : Row) (u : World) :=
  ∃ src v t arg replacement out, Prepared .replace slot h r.target src v t ∧ Evaluated t slot r.arg arg ∧
    Evaluated t slot r.replacement replacement ∧
    Applied (RegExpMatches.ops src ms) t v arg replacement out ∧ Observed r.expected out u

theorem stepped (ok : step slot ms h r = some u) :
    Step slot ms h r u := by
  obtain ⟨⟨src,v,t⟩,ready,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨arg,got,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨replacement,other,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨out,called,done⟩ := Assign.bind_some_iff.mp rest
  exact ⟨src,v,t,arg,replacement,out,prepared ready,evaluated got,evaluated other,
    applied_iff.mp called,observed done⟩

def execute (slot : Slot) (ms : Registry) :
    World → List Row → Option World
  | h,[] => some h
  | h,r :: rest => do
    let t ← step slot ms h r
    execute slot ms t rest

inductive Executed (slot : Slot) (ms : Registry) :
    World → List Row → World → Prop where
  | nil : Executed slot ms h [] h
  | cons : Step slot ms h r t → Executed slot ms t rest u →
      Executed slot ms h (r :: rest) u

theorem executed (ok : execute slot ms h rows = some u) :
    Executed slot ms h rows u := by
  induction rows generalizing h with
  | nil => cases ok;exact .nil
  | cons r rest ih =>
    rw [execute] at ok
    obtain ⟨t,first,next⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih next)

def check (p : Program) : Bool :=
  match begin p.localFields with
  | none => false
  | some (slot,x) => (execute slot x.methods x.heap p.rows).isSome

def Verified (p : Program) :=
  ∃ slot x t, Began p.localFields slot x ∧ Executed slot x.methods x.heap p.rows t

theorem verified (ok : check p = true) :
    Verified p := by
  unfold check at ok
  split at ok
  next => cases ok
  next slot x ready =>
    cases hit : execute slot x.methods x.heap p.rows with
    | none => rw [hit] at ok;cases ok
    | some t => exact ⟨slot,x,t,began ready,executed hit⟩

end JsProof.Test262.RegExpSubstitution
