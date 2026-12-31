import Test262FunctionClassThrowDerived
import Test262StringLiteralScan

/-! An indirect eval argument is built from primitive string literals
by left-associated addition. The combined text has its own scan. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
namespace JsProof.Test262.FunctionClassThrow
open Objects ErrorRealm
open Values (Text)
open Assign (bind_some_iff)

structure Pieces where
  head : Text
  tail : List Text
  deriving Lean.ToExpr

def cat (x : Text) : List Text → Option Text
  | [] => some x
  | y::ys => if Strings.allowed (x ++ y) then cat (x ++ y) ys else none

inductive Joined : Text → List Text → Text → Prop where
  | one : Strings.allowed x = true → Joined x [] x
  | more : Strings.allowed x = true → Strings.allowed (x ++ y) = true →
      Joined (x ++ y) ys z → Joined x (y::ys) z

theorem joined (bound : Strings.allowed x = true) (ok : cat x xs = some z) :
    Joined x xs z := by
  induction xs generalizing x with
  | nil => cases ok; exact .one bound
  | cons y ys ih =>
    rw [cat] at ok
    split at ok
    next valid => exact .more bound valid (ih valid ok)
    next => cases ok

abbrev Tokens := List Lex.Kind

def guarded : Lex.Tokens → Bool
  | [] | [_] => true
  | ⟨.word "return",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | _::ts => guarded ts

inductive Form where
  | implicit (name : String)
  | derived (named : Bool) (code : Body)
  deriving Lean.ToExpr

def code : Tokens → Option (Body × Tokens)
  | .rc :: xs => some (.empty,xs)
  | .word "return" :: .word "null" :: .semi :: .rc :: xs => some (.give .null,xs)
  | .word "return" :: .word "true" :: .semi :: .rc :: xs => some (.give (.flag true),xs)
  | .word "return" :: .word "false" :: .semi :: .rc :: xs => some (.give (.flag false),xs)
  | .word "return" :: .semi :: .rc :: xs => some (.give .undef,xs)
  | .word "return" :: .word "void" :: .decimal 0 :: .semi :: .rc :: xs =>
      some (.give .undef,xs)
  | _ => none

def derived (named : Bool) : Tokens → Option (Form × Tokens)
  | .word "extends" :: .word "Object" :: .lc :: .word "constructor" :: .lp ::
    .rp :: .lc :: xs => do
    let (b,.rc::ys) ← code xs | none
    return (.derived named b,ys)
  | _ => none

def expression : Tokens → Option (Form × Tokens)
  | .word "class" :: .lc :: .rc :: xs => some (.implicit "",xs)
  | .word "class" :: .word "C" :: .lc :: .rc :: xs => some (.implicit "C",xs)
  | .word "class" :: .word "C" :: xs => derived true xs
  | .word "class" :: xs => derived false xs
  | _ => none

def complete : Tokens → Option Form
  | .lp :: xs => do
    let (body,.rp::rest) ← expression xs | none
    match rest with
    | [] | [.semi] => some body
    | _ => none
  | .decimal 0 :: .comma :: xs => do
    let (body,rest) ← expression xs
    match rest with
    | [] | [.semi] => some body
    | _ => none
  | _ => none

end JsProof.Test262.FunctionClassThrow
