import Test262KeyedConstructor

/-!
Read a direct constructor on an array, a captured array, or no source.
The trace stores the exact wrapper body and how it forwards its
arguments. Ordinary appearance of a method name does not bind it.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedAdder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Leaf Item Initial Source)
open KeyedConstructor (ErrorName)

abbrev Tokens := KeyedTable.Tokens
def lexAll := KeyedScan.lexAll

inductive Monitor where
  | counter | pairs | entries | values
  deriving Repr, Lean.ToExpr, DecidableEq

structure Wrapper where
  monitor : Monitor
  original : String
  returns : Bool
  deriving Repr, Lean.ToExpr

inductive Change where
  | null
  | getter (e : ErrorName)
  | wrap (m : Wrapper)
  | restore (x : String)
  deriving Repr, Lean.ToExpr

inductive Feed where
  | direct (arg : Initial)
  | captured
  deriving Repr, Lean.ToExpr

inductive Check where
  | counter
  | length (x : String)
  | node (x : String) (n : Nat) (field : Option String)
  | proto (x : String)
  | size (x : String)
  deriving Repr, Lean.ToExpr

inductive Cmd where
  | user
  | variable (x : String) (value : Leaf)
  | capture (xs : List Item)
  | remember (x : String) (b : Brand)
  | counter
  | buffer (x : String)
  | change (b : Brand) (how : Change)
  | construct (b : Brand) (src : Feed) (name : Option String) (raises : Option ErrorName)
  | same (left : Check) (right : Leaf)
  | pair (i j : Nat)
  | list (expected : List Leaf)
  | belongs (x : String) (b : Brand)
  deriving Repr, Lean.ToExpr

def Cmd.helper : Cmd → Bool
  | .pair .. | .list .. => true
  | _ => false

def Cmd.observes : Cmd → Bool
  | .same .. | .pair .. | .list .. | .belongs .. | .construct _ _ _ (some _) => true
  | _ => false

structure Program where
  body : List Cmd
  deriving Repr, Lean.ToExpr

def Program.helper (p : Program) := p.body.any Cmd.helper

namespace Read
open KeyedTable.Read (Reader take word text items kind name)

def saved : Reader String := fun t => do
  let (x,t) ← word t
  guard (["mapSet","set","setAdd","add","realAdd"].contains x)
  return (x,t)

def buffer : Reader String := fun t => do
  let (x,t) ← word t
  guard (["results","_this","added"].contains x)
  return (x,t)

def member : Reader Brand := fun t => do
  let (b,t) ← kind t
  return (b,← take [.dot,.word "prototype",.dot,.word (KeyedTable.adder b).label] t)

def increment (t : Tokens) : Option Tokens := do
  let t ← KeyedScan.postfixInc (← take [.word "counter"] t)
  take [.semi] t

def monitor : Reader Monitor := fun t => do
  if let some u := take [.word "k",.comma,.word "v",.rp,.lc] t then
    let u ← increment u
    return (.pairs,← take [.word "results",.dot,.word "push",.lp,.lb,.word "k",.comma,
      .word "v",.rb,.rp,.semi,.word "_this",.dot,.word "push",.lp,.word "this",.rp,.semi] u)
  if let some u := take [.word "key",.comma,.word "value",.rp,.lc] t then
    return (.entries,← take [.word "results",.dot,.word "push",.lp,.lc,.word "_this",.colon,
      .word "this",.comma,.word "key",.colon,.word "key",.comma,.word "value",.colon,
      .word "value",.rc,.rp,.semi] u)
  let u ← take [.word "value",.rp,.lc] t
  if let some v := increment u then return (.counter,v)
  return (.values,← take [.word "added",.dot,.word "push",.lp,.word "value",.rp,.semi] u)

def forward (m : Monitor) (t : Tokens) : Option Tokens :=
  match m with
  | .pairs => take [.word "k",.comma,.word "v"] t
  | .entries => take [.word "key",.comma,.word "value"] t
  | .counter | .values => take [.word "value"] t

def change : Reader Cmd := fun t => do
  let (b,t) ← member t
  let t ← take [.eq] t
  if let some t := take [.word "null"] t then return (.change b .null,t)
  if let some (x,t) := saved t then return (.change b (.restore x),t)
  let (m,t) ← monitor (← take [.word "function",.lp] t)
  let ret := take [.word "return"] t
  let (x,t) ← saved (ret.getD t)
  let t ← forward m (← take [.dot,.word "call",.lp,.word "this",.comma] t)
  return (.change b (.wrap ⟨m,x,ret.isSome⟩),← take [.rp,.semi,.rc] t)

def getter : Reader Cmd := fun t => do
  let (b,t) ← kind (← take [.word "Object",.dot,.word "defineProperty",.lp] t)
  let (x,t) ← text (← take [.dot,.word "prototype",.comma] t)
  guard (decide (x = GeneratorMeta.ascii (KeyedTable.adder b).label))
  let (e,t) ← KeyedConstructor.Read.thrown true
    (← take [.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc] t)
  return (.change b (.getter e),← take [.rc,.rp] t)

end Read
end JsProof.Test262.KeyedAdder
