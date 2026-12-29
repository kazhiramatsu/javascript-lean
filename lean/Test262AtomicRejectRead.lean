import Test262AtomicRejectRun

/-!
The shared template scanner keeps the original raw and cooked units. The untagged diagnostic has exactly one constructor name substitution. The true argument to createTyped selects its named buffer syntax. It has no effect on the constructor list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicReject
open Objects.TypedArrays (Element)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text)
open TypedArrayFamily (Factory)
open AtomicAccess (Read)

open AsyncFromSync (take tight)
abbrev lex := TemplateValues.lex

def args : Nat → Read (List Nat)
  | 0,_ => none
  | _+1,⟨.rp,_⟩::t => some ([],t)
  | fuel+1,⟨.comma,_⟩::⟨.number n,_⟩::t => do
    let (tail,t) ← args fuel t
    pure (n :: tail,t)
  | _+1,_ => none

def message : Read (Text × Text) := fun t => do
  let ((first,.hole),t) ← TemplateValues.Read.segment true t | none
  let left ← first.cooked
  let t ← take [.word "TA",.dot,.word "name"] t
  let ((last,.final),t) ← TemplateValues.Read.segment false t | none
  let right ← last.cooked
  pure ((left,right),t)

def readProgram : Read Program := fun t => do
  let t ← take [.word "testWithNonAtomicsFriendlyTypedArrayConstructors",.lp,.lp] t
  let t ← take [.word "TA",.comma,.word "makeCtorArg",.rp] t
  let t ← take [.arrow,.lc] (← tight t)
  let t ← AtomicCell.createTyped true t
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma] t
  let t ← take [.word "function",.lp,.rp,.lc,.word "Atomics",.dot] t
  let ⟨.word key,_⟩::t := t | none
  let op ← AtomicAccess.opName key
  let (actual,t) ← args 4 (← take [.lp,.word "view"] t)
  let ((left,right),t) ← message (← take [.semi,.rc,.comma] t)
  let t ← take [.rp,.semi,.rc,.rp,.semi] t
  pure (⟨op,actual,left,right⟩,t)

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.AtomicReject
