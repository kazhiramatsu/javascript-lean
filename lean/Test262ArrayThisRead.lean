import Test262ArrayThisExplicit

/-!
A local variable and a property with the same spelling occupy
different storage. The source determines whether the property was
put on the global this value or on a newly constructed instance.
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

namespace Read

def iife : Parts := [.lp,.word "function",.lp,.rp,.lc]
def customHead : Parts := [.word "function",.word "innerObj",.lp,.rp,.lc]
def scopedName (name : String) : Bool :=
  match bytes name with
  | '_'::cs => !cs.isEmpty && cs.all (fun x => x == '_' || x.isDigit)
  | _ => false

def context : Reader (Scope × String × Bool × Bool) := fun t => do
  let ctor := take customHead t
  let inner := take iife t
  let outside := ctor.isNone && inner.isNone
  let (prop,t) ← word (← take [.word "this",.dot] (ctor.getD (inner.getD t)))
  guard (scopedName prop)
  let (v,t) ← bool (← take [.eq] t)
  let t ← take ([.semi] ++ if outside then iife else []) t
  let (localBool,t) ← initBool prop t
  let scope := if ctor.isSome then Scope.custom else Scope.iife outside
  return ((scope,prop,v,localBool),t)

def finish (s : Scope) (t : Tokens) : Option Tokens := do
  match s with
  | .iife _ => take [.rc,.rp,.lp,.rp,.semi] t
  | .custom => endAssertion (← take [.rc,.word "assert",.lp,.word "new",.word "innerObj",
      .lp,.rp,.dot,.word "retVal"] t)

def save : Parts := [.word "this",.dot,.word "retVal",.eq]

def eachShadow (s : Scope) (field : String) : Reader (Method × Datum × Datum) := fun t => do
  let (x,t) ← sourceOf "arr" (← take (resultBody field) t)
  let t ← endLine (← take (each none) t)
  match s with
  | .iife _ =>
    let (v,t) ← resultValue t
    return ((.forEach,x,.flag v),t)
  | .custom =>
    return ((.forEach,x,.flag true),← take (save ++ [.bang,.word "result",.semi]) t)

def someCall : Parts := [.word "arr",.dot,.word "some",.lp,.word "callbackfn",.rp]

def someShadow (s : Scope) : Reader (Method × Datum × Datum) := fun t => do
  let (x,t) ← sourceOf "arr" t
  match s with
  | .iife _ =>
    let (v,t) ← bEnd (← take (same ++ someCall ++ [.comma]) t)
    return ((.someOf,x,.flag v),t)
  | .custom =>
    return ((.someOf,x,.flag true),← take (save ++ [.bang] ++ someCall ++ [.semi]) t)

def output (m : Method) : Parts :=
  [.word "resArr"] ++ if m = .filter then [.dot,.word "length"] else [.lb,.decimal 0,.rb]

def collect (s : Scope) : Reader (Method × Datum × Datum) := fun t => do
  let (x,t) ← sourceOf "srcArr" t
  let (m,t) ← call (← take (binding "resArr" ++ [.word "srcArr"]) t)
  guard (m = .map ∨ m = .filter)
  let t ← take [.rp,.semi] t
  match s with
  | .iife _ =>
    let (v,t) ← datum (← take (same ++ output m ++ [.comma]) t)
    return ((m,x,v),← endAssertion t)
  | .custom =>
    let (v,t) ← datum (← eq3 (← take (save ++ output m) t))
    return ((m,x,v),← take [.semi] t)

def uses (s : Scope) (field : String) : Reader (Method × Datum × Datum) := fun t => do
  let t ← returned (← take (header false) t)
  let t ← take [.word "this",.dot,.word field,.semi,.rc] t
  someShadow s t <|> collect s t

def shadow (t : Tokens) : Option Program := do
  let ((s,k,outer,inner),t) ← context t
  let ((m,item,v),t) ← eachShadow s k t <|> uses s k t
  let [] ← finish s t | none
  return ⟨.shadow s k outer inner v,m,item⟩

end Read

def parse (t : Tokens) :=
  Read.strict t <|> Read.compareGlobal t <|> Read.explicit t <|> Read.shadow t <|> Read.empty t
end JsProof.Test262.ArrayThis
