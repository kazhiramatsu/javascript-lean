import Test262TypedSetPrimitiveCast

/-!
Ordered array-source calls over the same receiver. A power expression
stands for any Number result of the original intrinsic. Its value is
never substituted by a floating-point approximation in the checker.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetBigInt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)

open Assign (lengthKey indexKey)

open TypedSetGate (Lookup lookup)
open TypedArraySetup (Request Detached)
open TypedArrays.Transfer (branded inspect inspect_iff)
open TypedArrays (Capacity Slots Observe)
open TypedSetStore (Edit Edits image Hooks Concrete Representative)
open TypedStaticStore (record)
open TypedSetGate (isBig)
open TypedSetGate.Read (create literal endOf)

open TypedSetPrimitive (State Memory)
open TypedColumn (lane)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Answer where
  | values (xs : Column)
  | typeError
  | syntaxError
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Command where
  | set (items : List V) (expected : Answer)
  | power
  deriving Repr, Lean.ToExpr

structure Program where
  count : Nat
  steps : List Command
  deriving Repr, Lean.ToExpr

namespace Read

/-- Allow ASI only between a completed call or declaration and the
specific next identifier that the caller is about to consume. -/
def nextLine (next : String) (t : Tokens) : Option Tokens := do
  if let some t := take [.semi] t then return t
  let ⟨.word id,_,true⟩::_ := t | none
  guard (id = next)
  return t

def openSet : Parts := [.word "typedArray",.dot,.word "set",.lp]
def power : Parts :=
  [.word "Math",.dot,.word "pow",.lp,.decimal 2,.comma,.decimal 63,.rp]

def symbol : Parts := binding "s" ++ [.word "Symbol",.lp,.rp]

def tests : Nat → Nat → Reader Column
  | _,0,t => some ([],t)
  | i,n+1,t => do
    let t ← take (same ++ [.word "typedArray",.lb,.decimal i,.rb,.comma]) t
    let (.big x,t) ← datum t | none
    let (xs,t) ← tests (i+1) n (← finish t)
    return (.big x :: xs,t)

def value (hasSymbol : Bool) : Reader V := fun t => do
  if hasSymbol then
    if let some t := take [.word "s"] t then return (.symbol TypedSetGate.Id.symbol,t)
  let (x,t) ← datum t
  return (.primitive x,t)

def rejected (hasSymbol syntaxError : Bool) : Reader Command := fun t => do
  let t ← take (openSet ++ [.lb]) t
  let item := take power t
  let (action,t) ← match item with
    | some t => do
      guard (!syntaxError)
      pure (Command.power,t)
    | none => (value hasSymbol t).map fun (x,t) =>
      (.set [x] (if syntaxError then .syntaxError else .typeError),t)
  let t ← take [.rb,.rp,.semi,.rc] t
  return (action,← finish t)

def command (count : Nat) (hasSymbol : Bool) : Reader Command := fun t => do
  if let some t := take (raises "TypeError") t then return ← rejected hasSymbol false t
  if let some t := take (raises "SyntaxError") t then return ← rejected hasSymbol true t
  let (data,t) ← literal 11 (← take (openSet ++ [.lb]) t)
  let (xs,t) ← tests 0 count (← nextLine "assert" (← take [.rp] t))
  return (.set (data.map fun x => Objects.Value.primitive x) (.values xs),t)

def commands (n : Nat) (symbol : Bool) : Nat → Tokens → Option (List Command)
  | 0,_ => none
  | fuel+1,t => do
    if let some [] := take endOf t then return []
    let (x,t) ← command n symbol t
    return x :: (← commands n symbol fuel t)

end Read

def parse (t : Tokens) : Option Program := do
  let symbol := take Read.symbol t
  let rest := match symbol with
    | some t => Read.nextLine "testWithBigIntTypedArrayConstructors" t
    | none => some t
  let (.big,t) ← TypedCallback.Read.family (← rest) | none
  let t ← take (binding "typedArray" ++ [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp]) t
  let (n,t) ← nat t
  guard (0 < n ∧ n ≤ 10)
  let t ← Read.nextLine "assert" (← take [.rp,.rp] t)
  return ⟨n,← Read.commands n symbol.isSome 11 t⟩
end JsProof.Test262.TypedSetBigInt
