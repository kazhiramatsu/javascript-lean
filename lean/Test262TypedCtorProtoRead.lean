import ObjectTypedConstruction
import Test262TypedCallbackSyntax

/-!
The source determines the argument route, including no argument in
an object-labeled case. A previously declared operand must be used
by name. The actual target and the asserted prototype are independent.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorProto
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Visits)
open KeyedTable.Read (take word text Reader Atom)
open Assignments (ascii)
open TypedCallback.Read (binding raises simple same finish)
open ConstructorRealm (protoKey Realm)
open TypedArrays.Construction (Argument Geometry Constructs)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Target where
  | accessor | custom | current | remote
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Input where
  | absent | count (n : Nat) | buffer (shared : Bool) (bytes : Nat) | emptyObject | emptyList
  | concrete (src : Element) (n : Nat) | same
  deriving Repr, Lean.ToExpr

inductive Proto where
  | custom | current | remote
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Expected where
  | thrown
  | normal (which : Proto) (objectCtor : Option Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  target : Target
  arg : Input
  expected : Expected
  deriving Repr, Lean.ToExpr

namespace Read
abbrev Parts := List KeyedTable.Read.Atom

def family : Reader Family := fun t => do
  let (s,t) ← word t
  let fam ← match s with
    | "testWithTypedArrayConstructors" => some Family.numeric
    | "testWithBigIntTypedArrayConstructors" => some Family.big
    | _ => none
  return (fam,← take [.lp,.word "function",.lp,.word "TA",.rp,.lc] t)

def ending : Parts :=
  [.rc,.comma,.word "null",.comma,.lb,.str (ascii "passthrough"),.rb,.rp,.semi]

def small : Reader Nat := fun t => do
  let ⟨.decimal n,_,_⟩::rest := t | none
  guard (decide (n ≤ 64))
  return (n,rest)

def backing : Reader Input := fun t => do
  let (ctor,t) ← word (← take [.word "new"] t)
  guard (ctor = "ArrayBuffer" ∨ ctor = "SharedArrayBuffer")
  let (n,t) ← small (← take [.lp] t)
  return (.buffer (ctor == "SharedArrayBuffer") n,← take [.rp] t)

def accessor : Parts := binding "newTarget" ++ simple ++
  [.rc,.dot,.word "bind",.lp,.word "null",.rp,.semi,
   .word "Object",.dot,.word "defineProperty",.lp,.word "newTarget",.comma,
   .str (ascii "prototype"),.comma,.lc,.word "get",.lp,.rp,.lc,
   .word "throw",.word "new",.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.rp,.semi]

def realm : Parts := binding "other" ++ [.word "$262",.dot,.word "createRealm",.lp,.rp,
  .dot,.word "global",.semi] ++ binding "C" ++ [.word "new",.word "other",.dot,.word "Function",
  .lp,.rp,.semi,.word "C",.dot,.word "prototype",.eq,.word "null",.semi]

def target : Reader Target := fun t => do
  if let some t := take realm t then return (.remote,t)
  if let some t := take accessor t then return (.accessor,t)
  let t ← take [.word "function",.word "newTarget",.lp,.rp,.lc,.rc] t
  let assign : Parts := [.word "newTarget",.dot,.word "prototype",.eq]
  if let some t := take (binding "proto" ++ [.lc,.rc,.semi] ++ assign ++ [.word "proto",.semi]) t then
    return (.custom,t)
  return (.current,← take (assign ++ [.word "null",.semi]) t)

def prepared : Reader (String × Input) := fun t => do
  if let some t := take (binding "o") t then
    if let some t := take [.lc,.rc,.semi] t then return (("o",.emptyObject),t)
    return (("o",.emptyList),← take [.lb,.rb,.semi] t)
  let (ctor,t) ← word (← take (binding "sample" ++ [.word "new"]) t)
  let k ← match ctor with
    | "Int8Array" => some Element.int8
    | "BigInt64Array" => some Element.bigInt64
    | _ => none
  let t ← take [.lp] t
  let (n,t) := (small t).getD (0,t)
  return (("sample",.concrete k n),← take [.rp,.semi] t)

def beginScript : Reader (Target × Option (String × Input)) := fun t => do
  if let some t := take (binding "buffer") t then
    let (buffer,t) ← backing t
    let (owner,t) ← target (← take [.semi] t)
    return ((owner,some ("buffer",buffer)),t)
  let (owner,t) ← target t
  if let some (a,t) := prepared t then return ((owner,some a),t)
  return ((owner,none),t)

def argument (v : Option (String × Input)) : Reader Input := fun t => do
  if let some (name,x) := v then
    return (x,← take [.word name] t)
  if let some _ := take [.rb] t then return (.absent,t)
  if let some (n,t) := small t then return (.count n,t)
  if let some t := take [.lc,.rc] t then return (.emptyObject,t)
  if let some t := take [.word "new",.word "TA",.lp,.rp] t then return (.same,t)
  backing t

def result (custom abroad : Bool) : Reader Expected := fun t => do
  let checkCtor : Parts := same ++ [.word "ta",.dot,.word "constructor",.comma]
  let (claim,t) ← if let some t := take checkCtor t then do
      let (name,t) ← word t
      guard (name = "TA" ∨ name = "Object")
      pure (some (name == "Object"),← finish t)
    else pure (none,t)
  let t ← take (same ++ [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "ta",.rp,.comma]) t
  if let some t := take [.word "proto"] t then
    guard custom
    return (.normal .custom claim,← finish t)
  if let some t := take [.word "TA",.dot,.word "prototype"] t then
    return (.normal .current claim,← finish t)
  guard abroad
  let t ← take [.word "other",.lb,.word "TA",.dot,.word "name",.rb,.dot,.word "prototype"] t
  return (.normal .remote claim,← finish t)
end Read

def parse (t : Tokens) : Option Program := do
  let ((target,v),t) ← Read.beginScript t
  let (family,t) ← Read.family t
  let thrown := (take (raises "Test262Error") t).isSome
  let t ← take (if thrown then raises "Test262Error" else binding "ta") t
  let t ← take [.word "Reflect",.dot,.word "construct",.lp,.word "TA",.comma,.lb] t
  let (arg,t) ← Read.argument v t
  let name := if target = .remote then "C" else "newTarget"
  let t ← take [.rb,.comma,.word name,.rp,.semi] t
  let (claim,t) ← if thrown then do
      pure (Expected.thrown,← finish (← take [.rc] t))
    else Read.result (target == .custom) (target == .remote) t
  let [] ← take Read.ending t | none
  return ⟨family,target,arg,claim⟩
end JsProof.Test262.TypedCtorProto
