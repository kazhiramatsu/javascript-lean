import Test262StringBracedPadding

/-! Evaluate an ordered, string-valued concatenation. A fromCodePoint
piece always executes the Number conversion and the fragment check. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 3100000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringBraced
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open Objects.Compound.Power (Engine Inputs ExactAt)
open Assign (indexKey lengthKey)
open StringPointBulk (initial Names installed mathId powId)

inductive Term where
  | literal (s : Text)
  | call (cp : Nat)
  deriving Repr, Lean.ToExpr

def fragment : Term → Option Text
  | .literal s => if Strings.allowed s then some s else none
  | .call cp =>
    if cp ≤ 0x10ffff then do
      let t ← StringCodes.fragment .points (.ofNat cp)
      if Strings.allowed t then some t else none
    else none

inductive Piece : Term → Text → Prop where
  | literal : Text.Representable s → Piece (.literal s) s
  | call : cp ≤ 0x10ffff →
      StringCodes.Selected initial .points initial →
      StringCodes.Walk StringCalls.ops .points initial [] [arg cp] (.text s,initial) →
      Piece (.call cp) s

theorem piece (ok : fragment x = some s) : Piece x s := by
  cases x with
  | literal t =>
    rw [fragment] at ok
    split at ok
    next good => cases ok; exact .literal (Strings.allowed_iff.mp good)
    next => cases ok
  | call cp =>
    rw [fragment] at ok
    split at ok
    next small =>
      obtain ⟨t,f,ok⟩ := Assign.bind_some_iff.mp ok
      split at ok
      next v =>
        cases ok
        exact .call small installed.1 (.more (StringPointBulk.converted _ _)
          (StringCodes.fragment_iff.mp f) (.done (Strings.allowed_iff.mp v)))
      next => cases ok
    next => cases ok

def run (acc : Text) : List Term → Option Text
  | [] => some acc
  | t :: ts => do
    let s ← fragment t
    if Strings.allowed (acc ++ s) then run (acc ++ s) ts else none

inductive Ran : Text → List Term → Text → Prop where
  | done : Ran s [] s
  | next : Piece t s → Text.Representable (acc ++ s) →
      Ran (acc ++ s) ts out → Ran acc (t :: ts) out

theorem ran (ok : run acc ts = some s) : Ran acc ts s := by
  induction ts generalizing acc with
  | nil => cases ok; exact .done
  | cons t ts ih =>
    rw [run] at ok
    obtain ⟨x,v,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next good => exact .next (piece v) (Strings.allowed_iff.mp good) (ih rest)
    next => cases rest

end JsProof.Test262.StringBraced
