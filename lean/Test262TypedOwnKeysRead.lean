import Test262TypedOwnKeysOrdinary
import ObjectTypedOwnReflect

/-!
Read consecutive, fresh sample and result bindings. Symbol references
are resolved only against declarations actually encountered. A result
comparison has an explicit ordered array of keys.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayIndex (Prepared)
open TypedArrays.Keys (plan Ordinary)
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding family finish nat)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open ByteConversions (Column)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Source where
  | empty
  | factory (items : Column) (start : Option Nat)
  deriving Repr, Lean.ToExpr

structure Row where
  source : Source
  expected : List Key
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  style : Style
  rows : List Row
  deriving Repr, Lean.ToExpr

namespace Read

def symbol (x label : String) :=
  binding x ++ [.word "Symbol",.lp,.str (ascii label),.rp,.semi]

def shared : Parts := [.word "TypedArray",.dot,.word "prototype"]

def parent : Parts :=
  shared ++ [.lb,.decimal 3,.rb,.eq,.decimal 42,.semi] ++
  shared ++ [.dot,.word "bar",.eq,.decimal 42,.semi]

def shape : Reader Style := fun t => do
  if let some t := take (symbol "s1" "1" ++ symbol "s2" "2" ++ parent) t then return (.both,t)
  if let some t := take parent t then return (.words,t)
  if let some t := take (symbol "s" "1") t then return (.hidden,t)
  return (.bare,t)

def put (arg : String) (atKey : Parts) : Parts :=
  [.word arg] ++ atKey ++ [.eq,.decimal 42,.semi]

def hidden (atKey : Parts) : Parts :=
  [.word "Object",.dot,.word "defineProperty",.lp,.word "sample",.comma] ++
  atKey ++ [.comma,.lc,.word "value",.colon,.decimal 42,.comma,.word "enumerable",.colon,
    .word "false",.rc,.rp,.semi]

def additions (arg : String) : Style → Parts
  | .bare => []
  | .hidden => hidden [.word "s"] ++ hidden [.str (ascii "test262")]
  | style =>
    (if style = .both then
      put arg [.lb,.word "s1",.rb] ++ put arg [.lb,.word "s2",.rb] else []) ++
    put arg [.dot,.word "test262"] ++ put arg [.dot,.word "ecma262"]

def property (s : Style) : Reader Key := fun t => do
  if let some (x,t) := text t then return (.string x,t)
  let (x,t) ← word t
  match s,x with
  | .both,"s1" | .hidden,"s" => return (first,t)
  | .both,"s2" => return (second,t)
  | _,_ => none

def list (s : Style) : Nat → Reader (List Key)
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (x,t) ← property s t
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← list s fuel (← take [.comma] t)
    return (x::xs,t)

def source (f : Family) (s : Style) : Reader Source := fun t => do
  if let some t := take [.word "new",.word "TA",.lp,.rp,.semi] t then return (.empty,t)
  guard (s ≠ .hidden)
  let (xs,t) ← TypedCallback.Read.create f t
  if let some t := take [.dot,.word "subarray",.lp] t then
    let (i,t) ← nat t
    return (.factory xs (some i),← take [.rp,.semi] t)
  return (.factory xs none,← take [.semi] t)

def row (f : Family) (s : Style) (label : String) : Reader Row := fun t => do
  let arg := "sample" ++ label
  let out := "result" ++ label
  let (src,t) ← source f s (← take (binding arg) t)
  let t ← take (additions arg s ++ binding out ++ [.word "Reflect",.dot,.word "ownKeys",
    .lp,.word arg,.rp,.semi,.word "assert",.lp,.word "compareArray",.lp,
    .word out,.comma,.lb]) t
  let (xs,t) ← list s 16 t
  return (⟨src,xs⟩,← finish (← take [.rp] t))

def header (s : Style) : Reader Family := fun t => do
  if s ≠ .hidden then return ← family t
  let (name,t) ← word t
  let f ← match name with
    | "testWithTypedArrayConstructors" => some Family.numeric
    | "testWithBigIntTypedArrayConstructors" => some .big
    | _ => none
  return (f,← take [.lp,.word "function",.lp,.word "TA",.rp,.lc] t)

def rows (k : Family) (s : Style) : List String → Reader (List Row)
  | [],t => some ([],t)
  | label :: more,t => do
    let (x,t) ← row k s label t
    let (xs,t) ← rows k s more t
    return (x :: xs,t)

def labels : Style → List String
  | .bare => ["1","2","3","4"]
  | .hidden => [""]
  | .words | .both => ["1","2"]

end Read

def parse (t : Tokens) : Option Program := do
  let (s,t) ← Read.shape t
  let (f,t) ← Read.header s t
  let (xs,t) ← Read.rows f s (Read.labels s) t
  let [] ← TypedSpecies.Read.endAll t | none
  return ⟨f,s,xs⟩
end JsProof.Test262.TypedOwnKeys
