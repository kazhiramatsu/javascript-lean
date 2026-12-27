import ObjectAssignmentProperty
import Test262CompoundAccess
import Test262CompoundWriteSetup
import Test262ConstantNumbers

/-!
Read a protected own constant, a saved Math.E comparison, or a data
property defined with omitted attributes on a constructor prototype.
The explicit catch and readback determine the required Script mode.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentReadonly
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open CompoundAccess (constant require_eq)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Site where
  | maxValue | pi | e | infinity | undefined | arity
  | inherited (old : V)
  deriving Repr, Lean.ToExpr

inductive Seen where
  | caught
  | unchanged
  | inherited (own : Option V) (value : V)
  deriving Repr, Lean.ToExpr

structure Program where
  strict : Bool
  site : Site
  rhs : V
  observed : Seen
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal assertionEnd)

def beginCatch := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
  .word "function",.lp,.rp,.lc]

def assign (target : List Lexeme) (t : Tokens) : Option (V × Tokens) := do
  let (v,t) ← literal (← take (target ++ [.eq]) t)
  return (v,← take [.semi] t)

def protectedValue (t : Tokens) : Option Program := do
  let alias := take [.word "var",.word "global",.eq,.word "this",.semi] t
  let (holder,t) ← word (← beginCatch (alias.getD t))
  let (field,t) ← word (← take [.dot] t)
  let site ← match alias.isSome,holder,field with
    | true,"global","undefined" => some Site.undefined
    | true,"global","Infinity" => some Site.infinity
    | false,"Math","PI" => some Site.pi
    | false,"Number","MAX_VALUE" => some Site.maxValue
    | false,"Function","length" => some Site.arity
    | _,_,_ => none
  let (v,t) ← assign [] t
  let [] ← assertionEnd (← take [.rc] t) | none
  return ⟨true,site,v,.caught⟩

def saved (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "__e",.eq,.word "Math",.dot,.word "E",.semi] t
  let (v,t) ← assign [.word "Math",.dot,.word "E"] t
  let t ← take [.word "if",.lp,.word "Math",.dot,.word "E",.word "!==",.word "__e",
    .rp,.lc,.word "throw"] t
  sameLine t
  let (_,t) ← stringKey (← take [.word "new",.word "Test262Error",.lp] t)
  let [] ← take [.plus,.lp,.word "Math",.dot,.word "E",.rp,.rp,.semi,.rc] t | none
  return ⟨false,.e,v,.unchanged⟩

def same := take [.word "assert",.dot,.word "sameValue",.lp,.word "o",.dot]

def inherited (t : Tokens) : Option Program := do
  let field := Lexeme.str (GeneratorMeta.ascii "bar")
  let (old,t) ← literal (← take [.word "function",.word "foo",.lp,.rp,.lc,.rc,.semi,
    .word "Object",.dot,.word "defineProperty",.lp,.word "foo",.dot,.word "prototype",.comma,
    field,.comma,.lc,.word "value",.colon] t)
  let t ← take [.rc,.rp,.semi,.word "var",.word "o",.eq,.word "new",.word "foo",.lp,.rp,.semi] t
  let throwing := beginCatch t
  let (v,t) ← assign [.word "o",.dot,.word "bar"] (throwing.getD t)
  let (own,t) ← if throwing.isSome then do
    pure (none,← assertionEnd (← take [.rc] t))
  else do
    let (out,t) ← literal (← take [.word "hasOwnProperty",.lp,field,.rp,.comma] (← same t))
    pure (some out,← assertionEnd t)
  let (expected,t) ← literal (← take [.word "bar",.comma] (← same t))
  let [] ← assertionEnd t | none
  return ⟨throwing.isSome,.inherited old,v,.inherited own expected⟩
end Read

def parse (t : Tokens) : Option Program :=
  Read.protectedValue t <|> Read.saved t <|> Read.inherited t
end JsProof.Test262.AssignmentReadonly
