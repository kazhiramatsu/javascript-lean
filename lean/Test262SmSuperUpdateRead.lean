import Test262SmSuperDeleteNamed
import ObjectSuperStore

/-!
Read the assignment to the ordinary function's prototype before construction, then the class. Recognize -- as a contiguous punctuator. Accept ASI after the first object literal and enforce postfix line restrictions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperUpdate
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)


open SmSuperDelete (Finds Finished receiver enter Seen stack)

open SmSuperAccess (hooks)
open AsyncActivation (bindThis)


open SmSuperDispatch (number)
open Values (Number)
open Objects.Update (Operation Direction Position)

def decrement := Lexeme.word "#--"
def piece (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '-','-'::'>'::_ => none
  | '-','-'::more => some (.symbol decrement,more)
  | _,_ => SmGeneratorSyntax.piece line c cs
def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

structure Program where
  base : String
  other : String
  deriving Lean.ToExpr

def invoke (name : String) (t : Tokens) := do
  let t ← SmSuperDelete.firstNew name t
  finish (← take [.word "d",.dot,.word "test",.lp,.rp] t)

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← cls (← take [.word "function"] ts)
  guard (a != "d")
  let t ← take [.lp,.rp,.lc,.rc,.word a,.dot,.word "prototype",.eq,.lc,
    .word "test",.lp,.rp,.lc,decrement,.word "super",.lb,.number 1,.rb] t
  let t ← invoke a (← finish (← take [.rc,.rc] (← finish t)))
  let (b,t) ← cls (← take [.word "class"] t)
  guard (b != a && b != "d")
  let t ← take [.lc,.word "test",.lp,.rp,.lc,.word "super",.lb,.number 1,.rb] t
  let t ← finish (← take [.increment] (← tight t))
  let [] ← invoke b (← take [.rc,.rc] t) | none
  pure ⟨a,b⟩

end JsProof.Test262.SmSuperUpdate
