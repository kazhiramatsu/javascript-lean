import Test262StringNestedSpanNested
import Test262StringNestedSpanMath
import Test262StringPatternSyntax

/-! A strict comparison with a UTF-16 string cannot perform any
coercions. Prove the alternative with the repeated call is dead. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringNestedSpan
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplitTagged (substring mathId num text builtinMath ops)
open StringSplitOrder (Methods)


inductive Input where
  | borrowed (n : Nat)
  | localCall (n : Nat) (v : Text) (a b : Nat) (unused : String)
  deriving Lean.ToExpr

structure Program where
  choice : Input
  expected : Text
  deriving Lean.ToExpr

def execute : Input → Option (Text × World)
  | .borrowed n => math n
  | .localCall n v a b _ => nested n v a b

inductive Execution : Input → Text → World → Prop where
  | math : MathCall n s w → Execution (.borrowed n) s w
  | closure : StringPattern.Uninitialized z → Nested n v a b s w →
      Execution (.localCall n v a b z) s w

theorem executed (ok : execute x = some (s,t)) : Execution x s t := by
  cases x with
  | borrowed => exact .math (math_sound ok)
  | localCall => exact .closure (StringPattern.uninitialized _) (nested_sound ok)

def check (p : Program) :=
  match execute p.choice with
  | none => false
  | some (s,_) => decide (s = p.expected)

def Verified (p : Program) := ∃ t, Execution p.choice p.expected t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next => cases ok
  next s t ran =>
    have eq := of_decide_eq_true ok
    subst s
    exact ⟨t,executed ran⟩

end JsProof.Test262.StringNestedSpan
