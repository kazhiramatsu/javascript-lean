import Test262StringSpanCallsNested

/-! Omitted search strings still undergo ToString(undefined).
An omitted position follows the distinct lastIndexOf default. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSpanCalls
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplitTagged (num text)
open StringCalls (Method)
open StringSplitOrder (ops)
open StringSplitOrder (Methods)


def last := Method.search .lastIndexOf

def omitted (s : Text) := do
  let h ← selectMethod last base (text s)
  invoke last [] h (text s) []

def Omitted (s : Text) (d : Datum) (t : World) :=
  ∃ h, StringCalls.Lookup base last (text s) h ∧ Invoked last [] h (text s) [] d t

theorem omitted_sound (ok : omitted s = some (d,t)) : Omitted s d t := by
  unfold omitted at ok
  obtain ⟨_,read,ran⟩ := Assign.bind_some_iff.mp ok
  exact ⟨_,selected read,invoked ran⟩

inductive Input where
  | missing (s : Text)
  | localCall (m k : Method) (n : Nat) (v : Text) (a b : Nat) (unused : String)
  deriving Lean.ToExpr

structure Program where
  choice : Input
  expected : Datum
  deriving Lean.ToExpr

def execute : Input → Option (Datum × World)
  | .missing s => omitted s
  | .localCall m k n v a b _ => nested m k n v a b

inductive Execution : Input → Datum → World → Prop where
  | missing : Omitted s d t → Execution (.missing s) d t
  | closure : StringPattern.Uninitialized z → Nested m k n v a b d t →
      Execution (.localCall m k n v a b z) d t

theorem executed (ok : execute x = some (d,t)) : Execution x d t := by
  cases x with
  | missing => exact .missing (omitted_sound ok)
  | localCall => exact .closure (StringPattern.uninitialized _) (nested_sound ok)

def check (p : Program) :=
  match execute p.choice with
  | none => false
  | some (d,_) => decide (d = p.expected)

def Verified (p : Program) := ∃ t, Execution p.choice p.expected t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next => cases ok
  next d t ran =>
    have eq := of_decide_eq_true ok
    subst d
    exact ⟨t,executed ran⟩

end JsProof.Test262.StringSpanCalls
