import Test262TypedCtorBufferSyntax

/-!
Parse the complete callback and its entry selection. Standalone
argument failures have no buffer allocation. Inline fresh buffers are
distinct from two windows on one named backing store.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorBuffer
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open TypedArrays.Region (Fault Constructed)
open DataViews (Error)
open TypedCtorNew (Size)

namespace Read

def begin : Reader (Name × Bool) := fun t => do
  let (x,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] t)
  let expected ← match x with
    | "TypeError" => some Name.typeError
    | "Test262Error" => some Name.testError
    | "RangeError" => some Name.rangeError
    | _ => none
  let t ← take [.comma] t
  if let some t := take simple t then return ((expected,false),t)
  return ((expected,true),← take [.lp,.rp,.arrow] t)

def stop (arrow : Bool) (t : Tokens) : Option Tokens := do
  finish (← take (if arrow then [.rp] else [.rp,.semi,.rc]) t)

def fresh : Parts := [.word "new",.word "TA",.lp]

def reject (e : Env) : Reader Check := fun t => do
  let ((expected,arrow),t) ← begin t
  let (call,t) ← args e (← take (fresh ++ [.word "buffer"]) t)
  return (⟨call,.rejects expected⟩,← stop arrow t)

def size (e : Env) : Reader (TypedArrays.Entry.First × Name) := fun t => do
  let ((expected,arrow),t) ← begin t
  let (v,t) ← argument e (← take fresh t)
  let a ← match v with
    | .number n => some (TypedArrays.Entry.First.number n)
    | .symbol => some (.symbol 0)
    | _ => none
  return ((a,expected),← stop arrow t)

def list (read : Reader α) : Reader (List α) := fun t => do
  let (x,t) ← read t
  if let some (y,t) := read t then return ([x,y],t)
  return ([x],t)

def make (e : Env) (x : String) : Reader Call := fun t => do
  let (c,t) ← args e (← take (binding x ++ fresh ++ [.word "buffer"]) t)
  return (c,← take [.rp,.semi] t)

def identity (x : String) (rhs : Parts) (t : Tokens) : Option Tokens := do
  finish (← take (same ++ [.word x,.dot,.word "buffer",.comma] ++ rhs) t)

def observe (e : Env) (x : String) : Reader Check := fun t => do
  let (c,t) ← make e x t
  let t ← take (same ++ [.word x,.dot,.word "length",.comma]) t
  let (n,t) ← if let some t := take [.word "length"] t then do
      let n ← e.length
      pure (n,t)
    else nat t
  let t ← identity x [.word "buffer"] (← finish t)
  let t ← finish (← take (same ++ [.word x,.dot,.word "constructor",.comma,.word "TA"]) t)
  let t ← finish (← take (same ++ [.word "Object",.dot,.word "getPrototypeOf",.lp,.word x,
    .rp,.comma,.word "TA",.dot,.word "prototype"]) t)
  return (⟨c,.length n⟩,t)

def views (e : Env) : Reader (List Check) := fun t => do
  if let some (a,t) := observe e "ta1" t then
    let (b,t) ← observe e "ta2" t
    return ([a,b],t)
  let (c,t) ← make e "ta1" t
  let (d,t) ← make e "ta2" t
  let t ← identity "ta1" [.word "buffer"] t
  let t ← identity "ta2" [.word "buffer"] t
  let t ← identity "ta1" [.word "ta2",.dot,.word "buffer"] t
  return ([⟨c,.buffer⟩,⟨d,.buffer⟩],t)

def cohort : Reader Family := fun t => do
  let (s,t) ← word t
  let f ← match s with
    | "testWithTypedArrayConstructors" => some Family.numeric
    | "testWithBigIntTypedArrayConstructors" => some Family.big
    | _ => none
  return (f,← take [.lp,.word "function",.lp,.word "TAConstructor",.rp,.lc] t)

def inlineBuffer : Reader Program := fun t => do
  let (f,t) ← cohort t
  let (b,t) ← block {} (← take (binding "typedArray" ++ [.word "new",.word "TAConstructor",.lp]) t)
  let (c,t) ← args {} t
  let (n,t) ← KeyedTable.Read.number (← take ([.rp,.semi] ++ same ++
    [.word "typedArray",.dot,.word "byteOffset",.comma]) t)
  return (⟨f,false,.window b false [⟨c,.offset n⟩]⟩,← take ending (← finish t))

def accessor : Parts := binding "newTarget" ++ simple ++
  [.rc,.dot,.word "bind",.lp,.word "null",.rp,.semi,
   .word "Object",.dot,.word "defineProperty",.lp,.word "newTarget",.comma,
   .str (ascii "prototype"),.comma,.lc,.word "get",.lp,.rp,.lc] ++
   thrower ++ [.rc,.comma,.rc,.rp,.semi]

def early : Reader Program := fun t => do
  let (f,t) ← TypedCtorProto.Read.family (← take accessor t)
  let ((expected,arrow),t) ← begin t
  let t ← take [.word "Reflect",.dot,.word "construct",.lp,.word "TA",.comma,.lb,
    .word "Symbol",.lp,.rp,.rb,.comma,.word "newTarget"] t
  return (⟨f,false,.prototype expected⟩,← take ending (← stop arrow t))

def multi : Parts :=
  [.rc,.comma,.word "floatArrayConstructors",.dot,.word "concat",.lp,.lb,.word "Int32Array",
   .comma,.word "Int16Array",.comma,.word "Uint32Array",.comma,.word "Uint16Array",.rb,.rp,.rp,.semi]

def statements (e : Env) : Reader Body := fun t => do
  match e.backing with
  | none =>
    let (xs,t) ← list (size e) t
    return (.sizes xs,t)
  | some b =>
    if let some (xs,t) := list (reject e) t then
      return (.window b e.gone xs,t)
    let (xs,t) ← views e t
    return (.window b e.gone xs,t)

def main : Reader Program := fun t => do
  if let some r := inlineBuffer t then return r
  if let some r := early t then return r
  let (outer,t) ← setup false {} 6 t
  let (f,t) ← TypedCtorProto.Read.family t
  let (e,t) ← setup true outer 6 t
  let (b,t) ← statements e t
  if let some t := take ending t then return (⟨f,false,b⟩,t)
  guard (f = .numeric)
  return (⟨f,true,b⟩,← take multi t)

end Read

def parse (t : Tokens) : Option Program := do
  let (p,[]) ← Read.main t | none
  return p
end JsProof.Test262.TypedCtorBuffer
