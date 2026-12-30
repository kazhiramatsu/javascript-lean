import Test262SmSuperEvalRead

/-!
Read the three test methods separately. The dynamic Script is parsed from its cooked source and must match the entry point and consume the entire input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperEval
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)

def poison (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← textToken (← tight (← take [.word "throw"] t))
  pure (s,← take [.rc] (← finish t))

def beginTest (f : String) (t : Tokens) := do
  finishLine [.word "this",.dot,.word "reset",.lp,.rp] (← method f t)
def finishTest (t : Tokens) := do
  take [.rc] (← finishLine [.word "this",.dot,.word "asserts",.lp,.rp] t)
def clear (f : String) := finishLine [.word "this",.dot,.word f,.eq,.word "false"]
def marked (f : String) (t : Tokens) := do
  endCheck (← take [.word "this",.dot,.word f,.comma,.word "true"] (← same t))

def exercise (ts : Tokens) : Option Program := do
  let (want,t) ← base ts
  let (m,t) ← poison (← method "method" (← child t))
  let (g,t) ← poison (← getter "prop" t)
  let (s,t) ← poison (← setter "prop" "v" t)
  let (spread,t) ← three (← take [.word "let",.word "spread",.eq,.lb] (← beginTest "test" t))
  let t ← finishLine [.word "super",.dot,.word "method",.lp,SmSuperSpread.dots,
    .word "spread",.rp] (← finishLine [.rb] t)
  let t ← finishTest (← finish (← inc t))
  let (e,t) ← SmSuperAccess.evalArg (← beginTest "testInEval" t)
  let t ← beginTest "testInArrow" (← finishTest (← finish t))
  let (arrow,t) ← firstArg (← take [.lp] (← SmSuperAccess.arrow (← take [.lp] t)))
  let t ← finishTest (← finishLine [.rp,.rp,.lp,.rp] (← inc (← take [.comma] t)))
  let t ← finishLine [.word "this",.dot,.word "_prop",.eq,.number 0] (← method "reset" t)
  let t ← clear "getterCalled" (← clear "setterCalled" (← clear "methodCalled" t))
  let t ← method "asserts" (← take [.rc] t)
  let t ← marked "setterCalled" (← marked "getterCalled" (← marked "methodCalled" t))
  let (n,t) ← testValue "_prop" t
  let t ← SmSuperDelete.newCall "derived" (← take [.rc,.rc,.word "derivedInstance",.eq] t)
  let [] ← callOne "testInArrow" (← callOne "testInEval" (← callOne "test" t)) | none
  pure (.exercise ⟨want,m,g,s,spread,e,arrow,n⟩)

def parse (ts : Tokens) :=
  if (take [.word "let"] ts).isSome then exercise ts else basic ts

inductive Command where
  | get
  | set
  | drive (xs : Args)
  deriving DecidableEq, Lean.ToExpr

def inner (t : Tokens) : Option Command := do
  if (take [.word "super",.dot,.word "getValue"] t).isSome then
    let [] ← callGet t | none
    pure .get
  else if (take [.word "super",.dot,.word "setValue"] t).isSome then
    let [] ← callSet t | none
    pure .set
  else
    let (xs,t) ← firstArg t
    let [] ← finish (← inc (← finish t)) | none
    pure (.drive xs)

def decode (s : Text) := (SmStrictSyntax.tokens s).bind inner
def Parsed (s : Text) (e : Command) := ∃ ts, SmStrictSyntax.Spelled s ts ∧
  SmStrictSyntax.tokens s = some ts ∧ inner ts = some e

theorem decode_iff {s e} : decode s = some e ↔ Parsed s e := by
  constructor
  · intro yes
    obtain ⟨ts,lexed,parsed⟩ := unpack yes
    exact ⟨ts,SmStrictSyntax.spelled lexed,lexed,parsed⟩
  · rintro ⟨_,_,lexed,parsed⟩
    exact repack lexed parsed

end JsProof.Test262.SmSuperEval
