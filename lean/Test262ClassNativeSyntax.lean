import Test262KeyedTable
import Test262Heritage
import ObjectTypedArrayElement

/-!
Restricted source terms for synchronous, single-superconstructor
class programs. Names and observations are independent inputs.
Typed helper arguments cannot shadow the declarations they exercise.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassNative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Installed Memory)
open Heritage (World Builtin Arg Body Fault Input Birth)
open TypedArrays (Element Fixed)

abbrev Tokens := KeyedTable.Tokens
def lexAll := DataViewNumericScan.lexAll

structure Cuts where
  name : String
  count : Nat
  first : Nat
  last : Nat
  deriving Repr, Lean.ToExpr

structure Views where
  name : String
  buffer : String
  count : Nat
  deriving Repr, Lean.ToExpr

structure Executor where
  name : String
  count : Nat
  resolveTag : Text
  rejectTag : Text
  deriving Repr, Lean.ToExpr

structure Stores where
  name : String
  count : Nat
  i : Nat
  x : Nat
  j : Nat
  y : Nat
  length : Nat
  bytes : Nat
  left : Nat
  right : Nat
  label : Text
  deriving Repr, Lean.ToExpr

inductive TypedCase where
  | length (name : String) (count expected : Nat)
  | missing (first second : String)
  deriving Repr, Lean.ToExpr

inductive Program where
  | slice (p : Cuts)
  | view (p : Views)
  | promise (p : Executor)
  | stores (p : Stores)
  | typed (base : String) (code : TypedCase)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .typed .. => true
  | _ => false

namespace Read
open KeyedTable.Read (Reader take word text)

def name : Reader String := fun t => do
  let (x,t) ← word t
  guard (Realm.available x)
  return (x,t)

def cls : Reader String := fun t => do
  let (x,t) ← word t
  guard (Heritage.classBinding x)
  return (x,t)

def natural : Reader Nat
  | ⟨.decimal n,_,_⟩::ts => if n ≤ 65535 then some (n,ts) else none
  | _ => none

def derived (base : String) : Reader String := fun t => do
  let (x,t) ← cls (← take [.word "class"] t)
  guard (x != base)
  return (x,← take [.word "extends",.word base,.lc] t)

def variableOf (base : String) : Reader String := fun t => do
  let (x,t) ← name (← take [.word "var"] t)
  return (x,← take [.eq,.word "new",.word base,.lp] t)

def assertion := take [.word "assert",.dot,.word "sameValue",.lp]

def close (t : Tokens) : Option Tokens := do
  if let some t := take [.rp,.semi] t then return t
  let (_,t) ← text (← take [.comma] t)
  take [.rp,.semi] t

def numExpected : Reader Nat := fun t => do
  let (n,t) ← natural (← take [.comma] t)
  return (n,← close t)

def length (x prop : String) : Reader Nat := fun t => do
  numExpected (← take [.word x,.dot,.word prop] (← assertion t))

def throws (error target : String) :=
  take [.word "assert",.dot,.word "throws",.lp,.word error,.comma,.word "function",.lp,.rp,
    .lc,.word "new",.word target,.lp,.rp,.semi,.rc,.rp,.semi]

def checkInstance (x base : String) :=
  take [.word "assert",.lp,.word x,.word "instanceof",.word base,.rp,.semi]

def slice (t : Tokens) : Option Program := do
  let (x,t) ← derived "ArrayBuffer" t
  let (a,t) ← variableOf x (← take [.rc] t)
  let (n,t) ← natural t
  guard (decide (n ≤ 1024))
  let (b,t) ← name (← take [.rp,.semi,.word "var"] t)
  guard (a != b)
  let (i,t) ← natural (← take [.eq,.word a,.dot,.word "slice",.lp] t)
  let (j,t) ← natural (← take [.comma] t)
  let t ← checkInstance b x (← take [.rp,.semi] t)
  let [] ← checkInstance b "ArrayBuffer" t | none
  return .slice ⟨x,n,i,j⟩

def view (t : Tokens) : Option Program := do
  let (x,t) ← derived "DataView" t
  let (buf,t) ← variableOf "ArrayBuffer" (← take [.rc] t)
  let (n,t) ← natural t
  guard (decide (n ≤ 1024))
  let (v,t) ← variableOf x (← take [.rp,.semi] t)
  guard (v != buf)
  let t ← assertion (← take [.word buf,.rp,.semi] t)
  let t ← close (← take [.word v,.dot,.word "buffer",.comma,.word buf] t)
  let [] ← throws "TypeError" x t | none
  return .view ⟨x,buf,n⟩

def resolver (arg : String) (i : Nat) : Reader Text := fun t => do
  let (tag,t) ← text (← take [.word "typeof",.word arg,.lb,.decimal i,.rb,.comma] (← assertion t))
  return (tag,← close t)

def promise (t : Tokens) : Option Program := do
  let (x,t) ← derived "Promise" t
  let t ← throws "TypeError" x (← take [.rc] t)
  let (called,t) ← name (← take [.word "var"] t)
  let (args,t) ← name (← take [.eq,.word "false",.semi,.word "var"] t)
  let (result,t) ← variableOf x (← take [.semi] t)
  guard (called != args && args != result && result != called)
  let t ← take [.word "function",.lp,.rp,.lc,.word called,.eq,.word "true",.semi,
    .word args,.eq,.word "arguments",.semi,.rc,.rp,.semi] t
  let t ← take [.word "assert",.lp,.word called,.rp,.semi] t
  let (n,t) ← length args "length" t
  let (a,t) ← resolver args 0 t
  let (b,[]) ← resolver args 1 t | none
  return .promise ⟨x,n,a,b⟩
end Read
end JsProof.Test262.ClassNative
