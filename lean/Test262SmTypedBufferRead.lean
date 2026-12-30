import Test262SmTypedSearchRead
import Test262TypedCtorBufferRun
import Test262BufferCopyMake

/-!
Preserve each binding, every use, and omitted versus explicit undefined arguments. Identifier eligibility and disjoint declarations prevent shadowing the globals used by the checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedBuffer
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open TypedCtorBuffer (Argument Call Claim Check Backing Observable Satisfied)
open TypedArrayStates (targetId bufferId)
open TypedArrays.Region (Fault Constructed run)
open SmClassMembers (same endCheck)
open SmIntrinsicError (Ready Checked next)
open TryCatch (World)
open Values (Number)

abbrev lex := SmGeneratorSyntax.lex
abbrev piece := SmGeneratorSyntax.piece
abbrev scheme := SmGeneratorSyntax.scheme

structure Slot where
  name : String
  bytes : Nat
  deriving Lean.ToExpr

structure Bank where
  first : Slot
  other : Option Slot
  deriving Lean.ToExpr

def Bank.resolve (b : Bank) (name : String) : Option Slot :=
  if name = b.first.name then some b.first
  else b.other.bind fun s => if s.name = name then some s else none

inductive Claimant where
  | size (n : Nat)
  | reject
  deriving Lean.ToExpr

def Claimant.claim : Claimant → Claim
  | .size n => .length n
  | .reject => .rejects .rangeError

structure Step where
  name : String
  call : Call
  expect : Claimant
  deriving Lean.ToExpr

structure Program where
  bank : Bank
  checks : List Step
  deriving Lean.ToExpr

def binding (t : Tokens) : Option (Slot × Tokens) := do
  let (x,t) ← cls (← take [.word "var"] t)
  guard (!["undefined","ArrayBuffer","Int32Array","RangeError","assert"].contains x)
  let (n,t) ← number (← take [.eq,.word "new",.word "ArrayBuffer",.lp] t)
  pure (⟨x,n⟩,← take [.rp,.semi] t)

def argument (t : Tokens) : Option (Argument × Tokens) := do
  if let some t := take [.word "undefined"] t then return (.undef,t)
  if let some t := take [.minus,.number 1] t then return (.number (.ofInt (-1)),t)
  let (x,t) ← number t
  pure (.number (.ofNat x),t)

def optional (t : Tokens) : Option (Argument × Tokens) := do
  if let some t := take [.comma] t then argument t else pure (.missing,t)

def constructorCall (t : Tokens) : Option ((String × Call) × Tokens) := do
  let (x,t) ← cls (← take [.word "new",.word "Int32Array",.lp] t)
  let (a,t) ← optional t
  let (b,t) ← optional t
  pure ((x,⟨a,b⟩),← take [.rp] t)

def step (t : Tokens) : Option (Step × Tokens) := do
  if let some t := same t then
    let ((x,c),t) ← constructorCall t
    let (n,t) ← number (← take [.dot,.word "length",.comma] t)
    return (⟨x,c,.size n⟩,← endCheck t)
  let ((x,c),t) ← constructorCall (← throws "RangeError" t)
  pure (⟨x,c,.reject⟩,← endCheck t)

def steps : Nat → Tokens → Option (List Step)
  | _,[] => some []
  | 0,_ => none
  | f+1,t => do
    let (c,t) ← step t
    pure (c :: (← steps f t))

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← binding ts
  let (b,t) ← if let some (b,t) := binding t then do
    guard (a.name != b.name)
    pure (some b,t)
    else pure (none,t)
  let (q,t) ← step t
  pure ⟨⟨a,b⟩,q :: (← steps 18 t)⟩

end JsProof.Test262.SmTypedBuffer
