import Test262KeyedScan
import Test262NumericText
import ObjectStringConversion
import ObjectTag

/-!
Shared syntax for seven Set operations. A class with ordinary fields
has no Set data. Generator bodies are validated but never run in this
profile. Success of a record acquisition cannot certify a throw.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedRecord
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Operation := Keyed.Op
open ObjectBox (World)
open CompoundAccess (plain)

abbrev Tokens := KeyedScan.Tokens
abbrev lexAll := KeyedScan.lexAll

structure Shape where
  size : Datum
  has : Bool
  keys : Option (List Datum)
  deriving Repr, Lean.ToExpr

inductive Expr where
  | literal (leaf : KeyedTable.Leaf)
  | array (vs : List Datum)
  | collection (b : KeyedTable.Brand) (init : KeyedTable.Initial)
  | record (shape : Shape)
  | construct
  deriving Repr, Lean.ToExpr

inductive Route where
  | direct (x : String)
  | prototype (receiver : Expr)
  | alias (receiver : Expr)
  deriving Repr, Lean.ToExpr

structure Call where
  op : Operation
  route : Route
  other : Expr
  deriving Repr, Lean.ToExpr

inductive Property where
  | size | has | keys
  deriving Repr, Lean.ToExpr

def Property.key : Property → Key
  | .size => Keyed.sizeKey
  | .has => Keyed.hasKey
  | .keys => Keyed.keysKey

inductive Input where
  | ordinary (v : Datum)
  | object
  | coercion (v : Datum)
  deriving Repr, Lean.ToExpr

inductive Inspection where
  | aliasType (name : Text)
  | extensible (expected : Bool)
  | tag (expected : Text)
  | parent
  deriving Repr, Lean.ToExpr

inductive Cmd where
  | declare (x : String) (v : Expr)
  | alias (op : Operation)
  | cls (shape : Shape)
  | beginCount
  | count (n : Nat)
  | inspect (op : Operation) (k : Inspection)
  | write (x : String) (k : Property) (v : Input)
  | rejects (c : Call)
  deriving Repr, Lean.ToExpr

def Cmd.observes : Cmd → Bool
  | .inspect .. | .rejects .. | .count .. => true
  | _ => false

structure Program where
  body : List Cmd
  deriving Repr, Lean.ToExpr

namespace Read
open KeyedTable.Read (take word text label kind leaf Reader datum)
open KeyedScan (operation)

def name : Reader String := fun t => do
  let (x,t) ← word t
  guard (["s1","s2","s3","realSet","s","a","b","other"].contains x)
  return (x,t)

def arrow : Reader Bool := fun t => do
  if let some t := take [.word "undefined"] t then return (false,t)
  return (true,← take [.lp,.rp,.arrow,.lc,.rc] t)

def generator : Reader (Option (List Datum)) := fun t => do
  if let some t := take [.word "undefined"] t then return (none,t)
  let t ← take [.word "function",.word "*",.word "keys",.lp,.rp,.lc] t
  let (a,t) ← datum (← take [.word "yield"] t)
  let (b,t) ← datum (← take [.semi,.word "yield"] t)
  return (some [a,b],← take [.semi,.rc] t)

def size : Reader Datum := fun t => do
  let (v,t) ← datum t
  if let .text s := v then guard (decide (s = GeneratorMeta.ascii "string"))
  return (v,t)

def record : Reader Shape := fun t => do
  let (n,t) ← size (← take [.lc,.word "size",.colon] t)
  let (has,t) ← arrow (← take [.comma,.word "has",.colon] t)
  let (ks,t) ← generator (← take [.comma,.word "keys",.colon] t)
  let t ← take [.comma,.rc] t <|> take [.rc] t
  return (⟨n,has,ks⟩,t)

def cls : Reader Cmd := fun t => do
  let t ← take [.word "class",.word "MySetLike",.lc,.word "constructor",.lp,.rp,.lc] t
  let (n,t) ← size (← take [.word "this",.dot,.word "size",.eq] t)
  let (has,t) ← arrow (← take [.semi,.word "this",.dot,.word "has",.eq] t)
  let (ks,t) ← generator (← take [.semi,.word "this",.dot,.word "keys",.eq] t)
  return (.cls ⟨n,has,ks⟩,← take [.semi,.rc,.rc] t)

def expr : Reader Expr := fun t => do
  if let some (x,t) := name t then return (.literal (.localVar x),t)
  if let some t := take [.word "new",.word "MySetLike",.lp,.rp] t then return (.construct,t)
  if let some t := take [.word "new"] t then
    let (b,t) ← kind t
    let (vs,t) ← KeyedTable.Read.initial t
    return (.collection b vs,t)
  if let some t := take [.lb] t then
    let (vs,t) ← KeyedTable.Read.items datum .rb 10 t
    return (.array vs,t)
  if let some (shape,t) := record t then return (.record shape,t)
  let (v,t) ← leaf t
  match v with
  | .localVar _ | .field .. | .protoOf _ => none
  | _ => return (.literal v,t)

def member : Reader Operation := fun t => do
  operation (← take [.word "Set",.dot,.word "prototype",.dot] t)

def call : Reader Call := fun t => do
  if let some (x,t) := name t then
    let (op,t) ← operation (← take [.dot] t)
    let (v,t) ← expr (← take [.lp] t)
    return (⟨op,.direct x,v⟩,← take [.rp] t)
  let through := member t
  let (op,t) ← through <|> operation t
  let (self,t) ← expr (← take [.dot,.word "call",.lp] t)
  let (other,t) ← expr (← take [.comma] t)
  return (⟨op,if through.isSome then .prototype self else .alias self,other⟩,← take [.rp] t)

end Read
end JsProof.Test262.KeyedRecord
