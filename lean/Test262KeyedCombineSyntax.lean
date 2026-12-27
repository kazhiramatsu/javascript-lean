import ObjectKeyedCombineInvariant
import Test262KeyedRecord

/-!
Pristine Set and Map arguments, named Set subclasses, shallow data
literals and explicit observations. Calls retain the operand names,
read the method on the receiver and use a distinct result identity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedCombine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedTable (Brand Binding Ctor Initial)

abbrev State := KeyedTable.State
abbrev Operation := Keyed.Op
abbrev Tokens := KeyedScan.Tokens
abbrev lexAll := KeyedScan.lexAll

structure Call where
  receiver : String
  op : Operation
  other : String
  deriving Repr, Lean.ToExpr

inductive Expr where
  | localVar (x : String)
  | literal (d : Datum)
  | array (vs : List Datum)
  | construct (c : Ctor) (init : Initial)
  | adder
  | combine (call : Call)
  deriving Repr, Lean.ToExpr

inductive Override where
  | plain | methods | species
  deriving Repr, Lean.ToExpr

inductive Cmd where
  | bind (b : Binding) (x : String) (e : Expr)
  | same (a : Expr) (expected : Datum)
  | identity (x y : String) (equal : Bool)
  | belongs (x : String) (derived expected : Bool)
  | compare (set expected : Expr)
  | cls (which : Override)
  | patch
  | restore
  | leave
  deriving Repr, Lean.ToExpr

def Cmd.observes : Cmd → Bool
  | .same .. | .identity .. | .belongs .. | .compare .. => true
  | _ => false

def Cmd.compareArray : Cmd → Bool
  | .compare .. => true
  | _ => false

structure Program where
  body : List Cmd
  deriving Repr, Lean.ToExpr

def Program.helper (p : Program) := p.body.any Cmd.compareArray

namespace Read
open KeyedTable.Read (Reader take word datum items label)

def name : Reader String := fun t => do
  let (x,t) ← word t
  guard (["s1","s2","s3","s4","s5","s6","m1","m2","expected","expected2","combined",
    "combined2","result","originalAdd","count","sizeCount","hasCount","keysCount",
    "a","b","c","s","m","other","setlikeWithMinusZero"].contains x)
  return (x,t)

def array : Reader (List Datum) := fun t => do
  items datum .rb 65 (← take [.lb] t)

def item : Reader KeyedTable.Item := fun t => do
  if let some (xs,t) := array t then return (.array (xs.map KeyedTable.Leaf.literal),t)
  let (d,t) ← datum t
  return (.atom (.literal d),t)

def initial : Reader Initial := fun t => do
  if let some t := take [.lp,.rp] t then return (.omit,t)
  let (xs,t) ← items item .rb 65 (← take [.lp,.lb] t)
  return (.array xs,← take [.rp] t)

def ctor : Reader Ctor := fun t => do
  let (x,t) ← word t
  match x with
  | "MySet" => return (.derived x,t)
  | "Map" => return (.direct .map,t)
  | "Set" => return (.direct .set,t)
  | _ => none

def adder (t : Tokens) := take [.word "Set",.dot,.word "prototype",.dot,.word "add"] t

def expr : Reader Expr := fun t => do
  if let some (x,t) := name t then
    if let some t := take [.dot] t then
      let (op,t) ← KeyedScan.operation t
      let (other,t) ← name (← take [.lp] t)
      return (.combine ⟨x,op,other⟩,← take [.rp] t)
    return (.localVar x,t)
  if let some t := take [.word "new"] t then
    let (c,t) ← ctor t
    let (init,t) ← initial t
    return (.construct c init,t)
  if let some t := adder t then return (.adder,t)
  if let some (xs,t) := array t then return (.array xs,t)
  let (d,t) ← datum t
  return (.literal d,t)

def flagValue : Reader Bool := fun t => do
  let (.flag b,t) ← datum t | none
  return (b,t)

def assertion : Reader Cmd := fun t => do
  let t ← take [.word "assert",.dot] t
  if let some t := take [.word "compareArray",.lp,.lb,.word "..."] t then
    let (e,t) ← expr t
    let (expected,t) ← expr (← take [.rb,.comma] t)
    return (.compare e expected,← label t)
  let (a,t) ← expr (← take [.word "sameValue",.lp] t)
  if let .localVar x := a then
    if let ⟨.equal true false,_,_⟩::t := t then
      let (y,t) ← name t
      let (same,t) ← flagValue (← take [.comma] t)
      return (.identity x y same,← label t)
    if let some t := take [.word "instanceof"] t then
      let (kind,t) ← word t
      guard (kind == "Set" || kind == "MySet")
      let (yes,t) ← flagValue (← take [.comma] t)
      return (.belongs x (kind == "MySet") yes,← label t)
  let (d,t) ← datum (← take [.comma] t)
  return (.same a d,← label t)

end Read
end JsProof.Test262.KeyedCombine
