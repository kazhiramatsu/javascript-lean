import Test262IteratorResizeCallbackRead

/-!
Direct calls to the typed-array methods. Preserve the original binding of the view,
callback wrapper and all arguments. An Array.prototype call has different semantics.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Fill written extent Region Site Change owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site)
open IteratorResizeCallback (Case Handler Reply Expected)

abbrev Program := IteratorResizeCallback.Program
abbrev Tokens := Lex.Tokens
def lexAll := IteratorResizeCallback.lexAll

namespace Read
open IteratorResizeCallback.Read (method shared handler callbackName same compare values bind clear)

def arguments (f : Handler) (s : Site) : Reader (Method × Option Text) := fun t => do
  let (x,t) ← word (← take [.word s.name.text,.dot] t)
  let op ← method x
  let t ← take [.lp,.word (callbackName false f)] t
  match f.answer with
  | .bufferFold => guard (op = .reduceRight)
  | .typedZero => guard (op = .map)
  | _ => pure ()
  if op.folds then
    let (v,t) ← text (← take [.comma] t)
    return ((op,some v),← take [.rp] t)
  return ((op,none),← take [.rp] t)

def call (f : Handler) (s : Site) : Reader (Method × Option Text × Expected) := fun t => do
  if let some t := same t then
    let ((m,seed),t) ← arguments f s t
    let (v,t) ← datum (← take [.comma] t)
    return ((m,seed,.value v),← take [.rp,.semi] t)
  if let some t := compare t then
    let ((m,seed),t) ← arguments f s (← take [.word "ToNumbers",.lp] t)
    guard (m = .filter)
    return ((m,seed,.empty),← take [.rp,.comma,.lb,.rb,.rp,.semi] t)
  if let some t := take [.word "assert",.lp] t then
    let neg := take [.bang] t
    let ((m,seed),t) ← arguments f s (neg.getD t)
    return ((m,seed,.truth neg.isSome),← take [.rp,.semi] t)
  let ((m,seed),t) ← arguments f s t
  return ((m,seed,.ignore),← take [.semi] t)

def scenario (action : Handler) : Reader Case := fun t => do
  let t ← take [.word "for",.lp,.word "let",.word "ctor",.word "of",.word "ctors",.rp,.lc] t
  let early := clear false t
  let t ← bind false "rab" (early.getD t)
  let (s,t) ← site (← take [.word "CreateRabForTest",.lp,.word "ctor",.rp,.semi] t)
  let t ← if early.isNone then clear false t else some t
  -- `shared` requires let rab. Its initialized binding is still the exact
  -- buffer allocated above, so this single read followed by a write to
  -- the same mutable lexical binding preserves the stored identity.
  let t := (take [.word "rab",.eq,.word "rab",.semi] t).getD t
  let (after,t) ← nat (← bind false "resizeAfter" t)
  let (size,t) ← width (← bind false "resizeTo" (← take [.semi] t))
  let t ← take [.semi] t
  let ((m,seed,says),t) ← call action s t
  guard (action.fold = m.folds)
  let (xs,t) ← values t
  return (⟨s,⟨after,size⟩,m,action,seed,says,xs⟩,← take [.rc] t)

def loops (action : Handler) : Nat → Tokens → Option (List Case)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (c,t) ← scenario action t
    return c::(← loops action n t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (h,t) ← IteratorResizeCallback.Read.handler false (← IteratorResizeCallback.Read.shared ts)
  let list ← Read.loops h 8 t
  guard (!list.isEmpty)
  return ⟨list⟩
end JsProof.Test262.TypedRABCallback
