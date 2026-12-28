import Test262IteratorAccessSyntax

/-!
The source chooses either method dispatch on a default-derived class
or an explicit Function.prototype.call with a plain object as receiver.
Enforce agreement of the result binding and all later uses.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)
open IteratorTrace (bump localValue setLocal dispatch createHelper)
open IteratorStream (completed complete_ok)

namespace Read
open IteratorPlan.Read (optional binding)
open IteratorStream.Read (checkStart)

def arrow : Reader Body := fun t => do
  if let some t := take [.word "x",.arrow,.word "x"] t then return (.identity,t)
  let t ← take [.lp,.rp,.arrow] t
  if let some t := take [.lc,.rc] t then return (.constant .undef,t)
  if let some t := take [.lb,.rb] t then return (.emptyArray,t)
  let (v,t) ← datum t
  return (.constant v,t)

def value : Reader Body := fun t => do
  if let some t := take [.rc] t then return (.constant .undef,t)
  let t ← take [.word "return"] t
  if let some t := take [.lb,.word "v",.rb,.semi,.rc] t then return (.singleton,t)
  let t ← take [.word "v"] t
  if let ⟨.equal true false,_,_⟩::t := t then
    let (n,t) ← KeyedTable.Read.number t
    return (.equal n,← take [.semi,.rc] t)
  return (.identity,← take [.semi,.rc] t)

def observed (m : Method) : Reader Argument := fun t => do
  let t ← take [.word "function",.lp] t
  if m = .reduce then
    let t ← take [.word "memo",.comma,.word "v",.rp,.lc,.word "++"] t
    let (x,t) ← countVar t
    let t ← take [.semi,.word "memo",.dot,.word "push",.lp,.word "v",.rp,.semi,
      .word "return",.word "memo",.semi,.rc,.comma,.lb,.rb] t
    return (.callback (some x) .push,t)
  let (x,t) ← countVar (← take [.word "v",.rp,.lc,.word "++"] t)
  let (b,t) ← value (← take [.semi] t)
  return (.callback (some x) b,t)

def argument (m : Method) : Reader Argument := fun t => do
  match m with
  | .drop | .take =>
    let (n,t) ← IteratorStream.Read.limit t
    return (.limit n,t)
  | .toArray => return (.none,t)
  | _ =>
    if let some (a,t) := arrow t then return (.callback none a,t)
    observed m t

def call (borrow : Bool) : Reader Operation := fun t => do
  let t ← if borrow then take [.word "Iterator",.dot,.word "prototype",.dot] t
    else take [.word "iterator",.dot] t
  let (name,t) ← word t
  let m ← Method.ofName name
  let t ← if borrow then take [.dot,.word "call",.lp,.word "iter"] t else take [.lp] t
  let t ← if borrow && decide (m ≠ .toArray) then take [.comma] t else some t
  let (a,t) ← argument m t
  return (⟨m,a⟩,← take [.rp] t)

def compareStart := take [.word "assert",.dot,.word "compareArray",.lp]

def array : Reader (List Datum) := fun t => do
  let (xs,t) ← IteratorStream.Read.list datum (← take [.comma] t)
  return (xs,← take [.rp,.semi] t)

def direct : Reader (Operation × Target) := fun t => do
  if let some t := checkStart t then
    let (op,t) ← call false t
    let (v,t) ← datum (← take [.comma] t)
    return ((op,⟨none,.same v⟩),← take [.rp,.semi] t)
  if let some t := compareStart t then
    let (op,t) ← call false t
    let (xs,t) ← array t
    return ((op,⟨none,.compare xs⟩),t)
  let t ← take [.word "for",.lp,.word "const",.word "value",.word "of"] t
  let (op,t) ← call false t
  return ((op,⟨none,.consume⟩),← take [.rp,.semi] t)

def result (x : String) : Reader Receipt := fun t => do
  if let some t := compareStart t then
    let (xs,t) ← array (← take [.word x] t)
    return (.compare xs,t)
  if let some t := take [.word "for",.lp,.word "let",.word "e",.word "of",
      .word x,.rp,.semi] t then return (.consume,t)
  if let some t := take [.word "let",.lc,.word "done",.comma,.word "value",.rc,
      .eq,.word x,.dot,.word "next",.lp,.rp,.semi] t then return (.next,t)
  return (.discard,t)

def borrowed : Reader (Operation × Target) := fun t => do
  let (how,t) := binding t
  let (x,t) ← named ["iter","result","dropIter","takeIter"] t
  let (op,t) ← call true (← take [.eq] t)
  let (useResult,t) ← result x (← take [.semi] t)
  return ((op,⟨some (how,x),useResult⟩),t)

def source : Reader (Getter × List (String × Number)) := fun t => do
  if let some (g,t) := plain t then
    let (xs,t) ← many counter 6 t
    return ((g,xs),t)
  let (xs,t) ← many counter 6 t
  let (g,t) ← derived t
  return ((g,xs),t)

end Read

def parse (ts : Tokens) : Option Program := do
  let ((g,xs),t) ← Read.source ts
  let (prior,t) ← Read.many Read.check 9 t
  let ((op,target),t) ← if g.borrowed then Read.borrowed t else Read.direct t
  let (after,[]) ← Read.many Read.check 10 t | none
  let helper := match target.useResult with | .compare _ => true | _ => false
  guard (helper || !after.isEmpty)
  return ⟨g,xs,prior,op,target,after,helper⟩
end JsProof.Test262.IteratorAccess
