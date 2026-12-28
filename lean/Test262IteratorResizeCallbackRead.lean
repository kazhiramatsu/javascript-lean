import Test262IteratorResizeCallbackSyntax

/-!
The global and block-local versions expose different bindings.
All shared variables are assigned before a call. Restrict the harmless
rab self-assignment to the mutable path. Require the exact view name
from the new-expression at every borrowed call site.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Fill written extent Region Site Change owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site)
open Assign (lengthKey indexKey)

namespace Read

def arguments (wrapped : Bool) (f : Handler) (s : Site) : Reader (Method × Option Text) := fun t => do
  let (op,t) ← if wrapped then do
      pure (Method.find,← take [.word "ArrayFindHelper",.lp] t)
    else do
      let (x,t) ← word (← take [.word "Array",.dot,.word "prototype",.dot] t)
      pure (← method x,← take [.dot,.word "call",.lp] t)
  let t ← take [.word s.name.text,.comma,.word (callbackName wrapped f)] t
  match f.answer with
  | .bufferFold => guard (op = .reduceRight)
  | .typedZero => guard (op = .map)
  | _ => pure ()
  if op.folds then
    let (v,t) ← text (← take [.comma] t)
    return ((op,some v),← take [.rp] t)
  return ((op,none),← take [.rp] t)

def call (wrapped : Bool) (f : Handler) (s : Site) : Reader (Method × Option Text × Expected) := fun t => do
  if let some t := same t then
    let ((m,seed),t) ← arguments wrapped f s t
    let (v,t) ← datum (← take [.comma] t)
    return ((m,seed,.value v),← take [.rp,.semi] t)
  if let some t := compare t then
    let ((m,seed),t) ← arguments wrapped f s (← take [.word "ToNumbers",.lp] t)
    guard (m = .filter)
    return ((m,seed,.empty),← take [.rp,.comma,.lb,.rb,.rp,.semi] t)
  if let some t := take [.word "assert",.lp] t then
    let neg := take [.bang] t
    let ((m,seed),t) ← arguments wrapped f s (neg.getD t)
    return ((m,seed,.truth neg.isSome),← take [.rp,.semi] t)
  let ((m,seed),t) ← arguments wrapped f s t
  return ((m,seed,.ignore),← take [.semi] t)

def bind (wrapped : Bool) (name : String) (t : Tokens) : Option Tokens := do
  let t ← if wrapped then take [.word "const"] t else some t
  take [.word name,.eq] t

def clear (wrapped : Bool) (t : Tokens) : Option Tokens := do
  take [.lb,.rb,.semi] (← bind wrapped "values" t)

def scenario (outer : Option Handler) : Reader Case := fun t => do
  let wrapped := outer.isNone
  let t ← take [.word "for",.lp,.word "let",.word "ctor",.word "of",.word "ctors",.rp,.lc] t
  let early := clear wrapped t
  let t ← bind wrapped "rab" (early.getD t)
  let (s,t) ← site (← take [.word "CreateRabForTest",.lp,.word "ctor",.rp,.semi] t)
  let t ← if early.isNone then clear wrapped t else some t
  let t := if wrapped then t else (take [.word "rab",.eq,.word "rab",.semi] t).getD t
  let (after,t) ← nat (← bind wrapped "resizeAfter" t)
  let (size,t) ← width (← bind wrapped "resizeTo" (← take [.semi] t))
  let t ← take [.semi] t
  let (action,t) ← match outer with
    | some h => some (h,t)
    | none => handler true t
  let ((m,seed,says),t) ← call wrapped action s t
  guard (action.fold = m.folds)
  let (xs,t) ← values t
  return (⟨s,⟨after,size⟩,m,action,seed,says,xs⟩,← take [.rc] t)

def loops (outer : Option Handler) : Nat → Tokens → Option (List Case)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (c,t) ← scenario outer t
    return c::(← loops outer n t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (handler,t) ← match Read.helper ts with
    | some t => some (none,t)
    | none => do
      let (h,t) ← Read.handler false (← Read.shared ts)
      pure (some h,t)
  let list ← Read.loops handler 8 t
  guard (!list.isEmpty)
  return ⟨list⟩
end JsProof.Test262.IteratorResizeCallback
