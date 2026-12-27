import Test262ArgumentProbe
import TestNegativeTargetsGrammar

/-! The entire string passed to direct eval is scanned again.
The enclosing assertion catches a syntax error only for a restricted
assignment in strict code. One production contains a function expression
inside eval, another invokes eval inside an immediate function. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentContexts
open Objects DescriptorScripts

open Values Negative.Targets

inductive Context where
  | callback
  | immediate (name : String) (actuals : List Scalar)
  deriving Lean.ToExpr, Repr

structure Direct where
  context : Context
  code : Text
  deriving Lean.ToExpr, Repr

def significant : T → Bool
  | .space | .barrier => false
  | _ => true

def place : List T → Option Target
  | [.atom a,.assign .ordinary,.atom .literal]
  | [.atom a,.assign .ordinary,.atom .literal,.semi] => some (.atom a)
  | [.lp,.fn,.atom .name,.lp,.rp,.lc,.atom a,.assign .ordinary,.atom .literal,.semi,
     .rc,.lp,.rp,.rp,.semi] => some (.atom a)
  | _ => none

def Context.ready : Context → Bool
  | .callback => true
  | .immediate _ vs => (vs.mapM scalarValue).isSome

def Direct.inner (p : Direct) := p.code.map Char.ofNat

def Direct.check (strict : Bool) (p : Direct) : Bool :=
  p.context.ready && p.code.all (fun c => c < 128) &&
    match Negative.Targets.scan p.code.length p.inner with
    | some tokens => (place (tokens.filter significant)).any (invalid strict (.assign .ordinary))
    | none => false

def SyntaxFailure (strict : Bool) (p : Direct) : Prop :=
  p.context.ready = true ∧ p.code.all (fun c => c < 128) = true ∧
    ∃ tokens target, Negative.Targets.Scanned p.inner tokens ∧
      place (tokens.filter significant) = some target ∧
      ¬ Permitted strict (.assign .ordinary) target

theorem Direct.syntax {strict : Bool} {p : Direct} (ok : p.check strict = true) :
    SyntaxFailure strict p := by
  rw [Direct.check,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨entered,ascii⟩,bad⟩ := ok
  cases scan : Negative.Targets.scan p.code.length p.inner with
  | none => rw [scan] at bad; cases bad
  | some ts =>
    rw [scan] at bad
    change (place (ts.filter significant)).any _ = true at bad
    cases eq : place (ts.filter significant) with
    | none => rw [eq] at bad; cases bad
    | some t =>
      rw [eq] at bad
      exact ⟨entered,ascii,ts,t,Negative.Targets.scan_sound scan,eq,invalid_sound bad⟩

namespace Read
open DescriptorScripts.Parser

def direct : Tokens → Option Direct
  | [.word "eval",.lp,.text s,.rp,.semi,.rc,.rp,.semi] => some ⟨.callback,s⟩
  | .lp :: .word "function" :: .word x :: .lp :: .rp :: .lc :: .word "eval" ::
    .lp :: .text s :: .rp :: .semi :: .rc :: rest => do
    guard (localName x)
    let (args,[.semi,.rc,.rp,.semi]) ← invocationTail rest | none
    return ⟨.immediate x args,s⟩
  | _ => none

def assertion : Tokens → Option Direct
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "SyntaxError" :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: xs => direct xs
  | _ => none

end Read

end JsProof.Test262.ArgumentContexts
