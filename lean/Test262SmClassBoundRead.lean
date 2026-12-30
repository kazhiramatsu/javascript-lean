import Test262SmTargetCallRead
import Test262SmClassPropertyCount
import Test262SmClassHeritageGate

/-!
Read both bound calls including their captured receivers and arguments, the Function parameter and source, and the two distinct nested loop bindings. Require the same spread source and postincrement target as in the matching loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassBound
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open SmIntrinsicError (Ready Checked next)

abbrev lex := SmTargetCall.lex
abbrev piece := SmTargetCall.piece
abbrev scheme := SmTargetCall.scheme

structure Experiment where
  receiver : Nat
  capture : Nat
  expected : Nat
  deriving Lean.ToExpr

structure Program where
  parameter : Text
  source : Text
  instanceOf : Bool
  first : Experiment
  detached : Experiment
  outer : Nat
  inner : Nat
  deriving Lean.ToExpr

def captures (t : Tokens) : Option (Nat × Nat × Tokens) := do
  let (v,t) ← number (← take [.lc,.word "bar",.colon] t)
  let (x,t) ← number (← take [.rc,.comma] t)
  pure (v,x,← finish (← take [.rp] t))

def assertion (v x : Nat) (t : Tokens) : Option (Experiment × Tokens) := do
  let (y,t) ← number (← take [.word "bound",.lp,.rp,.comma] (← same t))
  pure (⟨v,x,y⟩,← endCheck t)

def loop (name : String) (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.word "for",.lp,.word "let",.word name,.eq,.number 0,
      .semi,.word name,SmStrictRebind.less] t)
  guard (0 < n ∧ n ≤ 128)
  let t ← tight (← take [.semi,.word name] t)
  pure (n,← take [.increment,.rp,.lc] t)

def append (array name : String) :=
  take [.word array,.dot,.word "push",.lp,.word name,.rp,.semi]

def parse (t : Tokens) : Option Program := do
  let t ← take [.word "class",.word "func",.word "extends",.word "Function",.lc,.rc,
    .word "let",.word "inst",.eq,.word "new",.word "func",.lp] t
  let (x,t) ← textToken t
  let (body,t) ← textToken (← take [.comma] t)
  let (v,a,t) ← captures (← take [.rp,.semi,.word "let",.word "bound",.eq,.word "inst",
    .dot,.word "bind",.lp] t)
  let (inherits,t) ← booleanToken (← take [.word "bound",.word "instanceof",.word "func",
    .comma] (← same t))
  let (first,t) ← assertion v a (← endCheck t)
  let t ← take [.word "Object",.dot,.word "setPrototypeOf",.lp,.word "inst",.comma,
    .word "null",.rp,.semi,.word "bound",.eq,.word "Function",.dot,.word "prototype",
    .dot,.word "bind",.dot,.word "call",.lp,.word "inst",.comma] t
  let (w,b,t) ← captures t
  let t ← endCheck (← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "bound",
    .rp,.comma,.word "null"] (← same t))
  let (second,t) ← assertion w b t
  let t ← take [.word "function",.word "toBind",.lp,.rp,.lc,.rc,.word "var",.word "boundArgs",
    .eq,.lb,.rb,.semi] t
  let (n,t) ← loop "i" t
  let t ← take [.word "let",.word "bound",.eq,.word "toBind",.dot,.word "bind",.lp,
    .word "undefined",.comma,SmSuperSpread.dots,.word "boundArgs",.rp,.semi]
      (← append "boundArgs" "i" t)
  let t ← take [.word "bound",.dot,.word "prototype",.eq,.lc,.rc,.semi,
    .word "class",.word "test",.word "extends",.word "bound",.lc,.rc,.semi,
    .word "let",.word "passedArgs",.eq,.lb,.rb,.semi] t
  let (m,t) ← loop "j" t
  let t ← same (← append "passedArgs" "j" t)
  let t ← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "new",.word "test",
    .lp,SmSuperSpread.dots,.word "passedArgs",.rp,.rp,.comma,.word "test",.dot,
    .word "prototype"] t
  let [] ← take [.rc,.rc] (← endCheck t) | none
  pure ⟨x,body,inherits,first,second,n,m⟩

-- Only the single simple formal and body with no escaping delimiters
-- below are admitted. Check the inner grammar again after cooking.
def bodyText := ascii "return this.bar + x"

def readBody (ts : Tokens) : Option Unit := do
  let [] ← take [.word "this",.dot,.word "bar",.plus,.word "x"]
      (← tight (← take [.word "return"] ts)) | none
  pure ()

def legal (p : Program) :=
  decide (p.parameter = ascii "x" ∧ p.source = bodyText) &&
    ((SmStrictSyntax.tokens p.source).bind readBody).isSome

def Spelled (p : Program) :=
  p.parameter = ascii "x" ∧ p.source = bodyText ∧ ∃ t, SmStrictSyntax.Spelled p.source t ∧
    SmStrictSyntax.tokens p.source = some t ∧ readBody t = some ()

theorem legal_iff {p} : legal p = true ↔ Spelled p := by
  constructor
  · intro ok
    obtain ⟨same,hit⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨x,b⟩ := of_decide_eq_true same
    cases checked : (SmStrictSyntax.tokens p.source).bind readBody with
    | none => rw [checked] at hit;cases hit
    | some a =>
      cases a
      obtain ⟨_,tokens,done⟩ := unpack checked
      exact ⟨x,b,_,SmStrictSyntax.spelled tokens,tokens,done⟩
  · rintro ⟨x,b,_,_,tokens,done⟩
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨x,b⟩,congrArg Option.isSome (repack tokens done)⟩

end JsProof.Test262.SmClassBound
