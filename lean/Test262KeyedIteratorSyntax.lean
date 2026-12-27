import ObjectKeyedVisit
import Test262KeyedTable

/-!
All three iterator views share a receiver table. The additional
statements bind ordinary iterator and result objects, advance an iterator
or inspect a data property. Other ordinary operations use the preceding
keyed collection profile in the same mutable store.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedIterator
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed (Cursor Scan Entry)
open KeyedTable (Brand Binding Leaf)
open ObjectBox (World)

abbrev Tokens := KeyedTable.Tokens
abbrev lexAll := KeyedTable.lexAll

inductive View where
  | keys | values | entries
  deriving Repr, DecidableEq, Lean.ToExpr

def View.label : View → String
  | .keys => "keys"
  | .values => "values"
  | .entries => "entries"

inductive Field where
  | value | done | first | second | length
  deriving Repr, Lean.ToExpr

inductive Command where
  | regular (e : KeyedTable.Command)
  | beginIter (x coll : String) (view : View)
  | declare (x : String)
  | next (iter : String) (dest : Option (Binding × String))
  | compare (x : String) (field : Field) (expected : Leaf)
  | aliases (b : Brand) (v : View) (other : Brand) (w : View)
  | parent (made expected : Brand)
  deriving Repr, Lean.ToExpr

def Command.observes : Command → Bool
  | .compare .. | .aliases .. | .parent .. => true
  | _ => false

structure Program where
  body : List Command
  deriving Repr, Lean.ToExpr

namespace Read
open KeyedTable.Read (take word name label kind leaf Reader)

def view : Reader View
  | ⟨.word "keys",_,_⟩::t => some (.keys,t)
  | ⟨.word "values",_,_⟩::t => some (.values,t)
  | ⟨.word "entries",_,_⟩::t => some (.entries,t)
  | _ => none

def iter : Reader String := fun t => do
  let (x,t) ← word t
  guard (["e","iterator","iter","it","it1","it2"].contains x)
  return (x,t)

def result : Reader String := fun t => do
  let (x,t) ← word t
  guard (["n","result","r","r1","r2"].contains x)
  return (x,t)

def start : Reader Command := fun t => do
  let (x,t) ← iter (← take [.word "var"] t)
  let (a,t) ← name (← take [.eq] t)
  let (v,t) ← view (← take [.dot] t)
  return (.beginIter x a v,← take [.lp,.rp] t)

def advance (dest : Option (Binding × String)) : Reader Command := fun t => do
  let (i,t) ← iter t
  return (.next i dest,← take [.dot,.word "next",.lp,.rp] t)

def assigned : Reader Command := fun t => do
  let declared := take [.word "var"] t
  let (x,t) ← result (declared.getD t)
  if let some t := take [.eq] t then
    let b := if declared.isSome then Binding.mutableVar else Binding.update
    advance (some (b,x)) t
  else
    guard declared.isSome
    return (.declare x,t)

def field : Reader Field := fun t => do
  if let some t := take [.dot,.word "done"] t then return (.done,t)
  let t ← take [.dot,.word "value"] t
  if let some t := take [.lb,.decimal 0,.rb] t then return (.first,t)
  if let some t := take [.lb,.decimal 1,.rb] t then return (.second,t)
  if let some t := take [.dot,.word "length"] t then return (.length,t)
  return (.value,t)

def aliases : Reader Command := fun t => do
  let (b,t) ← kind t
  let (v,t) ← view (← take [.dot,.word "prototype",.dot] t)
  let (c,t) ← kind (← take [.comma] t)
  let (w,t) ← view (← take [.dot,.word "prototype",.dot] t)
  return (.aliases b v c w,← label t)

def parent : Reader Command := fun t => do
  let (b,t) ← kind (← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "new"] t)
  let (c,t) ← kind (← take [.lp,.rp,.rp,.comma] t)
  return (.parent b c,← label (← take [.dot,.word "prototype"] t))

def assertion : Reader Command := fun t => do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] t
  if let some a := aliases t <|> parent t then return a
  let (x,t) ← result t
  let (k,t) ← field t
  let (v,t) ← leaf (← take [.comma] t)
  return (.compare x k v,← label t)

def regular : Reader Command := fun t => do
  let (cmd,t) ← KeyedTable.Read.ordinary t
  return (.regular cmd,t)

def commands : Nat → Tokens → Option (List Command)
  | _, [] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← start t <|> assigned t <|> advance none t <|> assertion t <|> regular t
    return x::(← commands n (← KeyedTable.Read.endStmt t))

end Read

def parse (t : Tokens) : Option Program := do
  let xs ← Read.commands 128 t
  guard (xs.any Command.observes)
  return ⟨xs⟩
end JsProof.Test262.KeyedIterator
