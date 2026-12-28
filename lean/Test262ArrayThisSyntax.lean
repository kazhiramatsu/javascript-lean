import Test262IteratorMutateWrites

/-!
A callback directive affects this binding independently of Script
strictness. A backslash-free source makes the directive token exact.
Function names, formals and the expressions checked after the call
cannot replace any intrinsic the projected execution reads.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayThis
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom

def lexAll (s : String) : Result Tokens :=
  if (bytes s).contains '\\' then reject "syntax" "escaped directive"
  else IteratorCells.lexAll s

inductive Site where
  | object | array | inherited | own | function
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Scope where
  | iife (outside : Bool)
  | custom
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Form where
  | strict (start : Bool) (fold : Bool) (seed : Option Datum) (returns : Bool)
  | compareGlobal (want : Bool)
  | explicit (site : Site) (outer inner want : Bool)
  | shadow (scope : Scope) (prop : String) (outer inner : Bool) (assertion : Datum)
  | empty
  deriving Repr, Lean.ToExpr

structure Program where
  form : Form
  method : Method
  item : Datum
  deriving Repr, Lean.ToExpr

def Form.mode : Form → Option Bool
  | .strict .. | .shadow .. | .compareGlobal .. => some false
  | .explicit .. | .empty => none

namespace Read

def bool : Reader Bool
  | ⟨.word "true",_,_⟩::t => some (true,t)
  | ⟨.word "false",_,_⟩::t => some (false,t)
  | _ => none

def eq3 : Tokens → Option Tokens
  | ⟨.equal true false,_,_⟩::t => some t
  | _ => none

def endLine : Tokens → Option Tokens
  | ⟨.semi,_,_⟩::t => some t
  | first@⟨.word "assert",_,true⟩::t => some (first::t)
  | first@⟨.word "this",_,true⟩::t => some (first::t)
  | _ => none

theorem no_continuation (i : Nat) (t : Tokens) :
    endLine (⟨.word "assert",i,false⟩::t) = none ∧ endLine (⟨.lp,i,true⟩::t) = none := ⟨rfl,rfl⟩

def returned : Tokens → Option Tokens
  | ⟨.word "return",_,_⟩::(a::t) => if a.line then none else some (a::t)
  | _ => none

theorem no_split_return (i j : Nat) (k : Lex.Kind) (t : Tokens) :
    returned (⟨.word "return",i,false⟩::⟨k,j,true⟩::t) = none := rfl

def header (fold : Bool) : Parts :=
  [.word "function",.word "callbackfn",.lp] ++
    (if fold then [.word "prevVal",.comma,.word "curVal"] else [.word "val"]) ++
    [.comma,.word "idx",.comma,.word "obj",.rp,.lc]

def single : Reader Datum := fun t => do
  let (x,t) ← datum (← take [.lb] t)
  return (x,← take [.rb] t)

def sourceOf (x : String) : Reader Datum := fun t => do
  let (v,t) ← single (← take (binding x) t)
  return (v,← take [.semi] t)

def method : String → Option Method
  | "every" => some .every
  | "some" => some .someOf
  | "forEach" => some .forEach
  | "map" => some .map
  | "filter" => some .filter
  | "reduce" => some .reduce
  | "reduceRight" => some .reduceRight
  | _ => none

def call : Reader Method := fun t => do
  let (name,t) ← word (← take [.dot] t)
  return (← method name,← take [.lp,.word "callbackfn"] t)

def bEnd : Reader Bool := fun t => do
  let (v,t) ← bool t
  return (v,← endAssertion t)

def initBool (x : String) : Reader Bool := fun t => do
  let (v,t) ← bool (← take (binding x) t)
  return (v,← take [.semi] t)

def strict (t : Tokens) : Option Program := do
  let (init,t) ← initBool "innerThisCorrect" t
  let fold := (take (header true) t).isSome
  let t ← take (header fold ++ [.str (ascii "use strict"),.semi,.word "innerThisCorrect",
    .eq,.word "this"]) t
  let (v,t) ← bool (← returned (← take [.word "undefined",.semi] (← eq3 t)))
  let (x,t) ← single (← take [.semi,.rc] t)
  let (m,t) ← call t
  guard (m.folds == fold)
  let (seed,t) ← match take [.comma] t with
    | some u => (datum u).map (fun a => (some a.1,a.2))
    | none => some (none,t)
  guard (seed.isSome == fold)
  let [] ← endAssertion (← take [.rp,.semi,.word "assert",.lp,.word "innerThisCorrect"] t) | none
  return ⟨.strict init fold seed v,m,x⟩

def compareGlobal (t : Tokens) : Option Program := do
  let t ← returned (← take (binding "global" ++ [.word "this",.semi] ++ header false) t)
  let (x,t) ← sourceOf "arr" (← take [.word "global",.semi,.rc] (← eq3 (← take [.word "this"] t)))
  let (b,[]) ← bEnd (← take (same ++ [.word "arr",.dot,.word "every",.lp,.word "callbackfn",
    .rp,.comma]) t) | none
  return ⟨.compareGlobal b,.every,x⟩

def empty (t : Tokens) : Option Program := do
  let (x,t) ← single (← take (binding "newArr") t)
  let [] ← endAssertion (← take [.dot,.word "filter",.lp,.word "function",.lp,.rp,.lc,.rc,.rp,
    .semi,.word "assert",.lp,.word "Array",.dot,.word "isArray",.lp,.word "newArr",.rp] t) | none
  return ⟨.empty,.filter,x⟩

end Read
end JsProof.Test262.ArrayThis
