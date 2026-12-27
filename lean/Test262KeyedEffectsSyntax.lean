import Test262KeyedLike

/-!
Literal-valued callbacks for effects during GetSetRecord and live Set
composition. Getter labels, conditional mutations, collection operands,
iterator data and all expected observations are separate source terms.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Operation := Keyed.Op
abbrev Tokens := KeyedLike.Tokens
abbrev lexAll := KeyedLike.lexAll

inductive Edit where
  | insert (d : Datum)
  | erase (d : Datum)
  | log (text : Text)
  deriving Repr, Lean.ToExpr

inductive Reply where
  | yes (b : Bool)
  | includes (values : List Datum)
  | indexOf (values : List Datum)
  | abrupt
  deriving Repr, Lean.ToExpr

structure Arm where
  matchValue : Datum
  effects : List Edit
  stop : Option Reply
  deriving Repr, Lean.ToExpr

structure Has where
  before : List Edit := []
  arms : List Arm := []
  fallback : Reply := .abrupt
  deriving Repr, Lean.ToExpr

structure Traced where
  values : List Datum
  readNext : Text
  callNext : Text
  readDone : Text
  readValue : Text
  deriving Repr, Lean.ToExpr

structure Changing where
  values : List Datum
  onlyFirst : Bool
  thenDo : List Edit
  limit : Option Nat
  deriving Repr, Lean.ToExpr

inductive Feed where
  | forbidden
  | generator (steps : List (List Edit × Datum))
  | failingGenerator
  | changing (body : Changing)
  | tracing (body : Traced)
  | counting (values : List Datum)
  deriving Repr, Lean.ToExpr

structure Protocol where
  count : Number
  coerced : Option (Text × Text) := none
  getHas : Option (List Edit) := none
  has : Has
  getKeys : Option (List Edit) := none
  callKeys : List Edit := []
  feed : Feed
  deriving Repr, Lean.ToExpr

inductive Expected where
  | array (values : List Datum)
  | bool (value : Bool)
  deriving Repr, Lean.ToExpr

inductive Check where
  | live (values : List Datum)
  | order (events : List Text)
  | counts (next close : Nat)
  deriving Repr, Lean.ToExpr

structure Exercise where
  input : List Datum
  op : Operation
  expected : Expected
  second : Check
  deriving Repr, Lean.ToExpr

structure Program where
  arg : Protocol
  body : List Exercise
  deriving Repr, Lean.ToExpr

def Check.helper : Check → Bool
  | .counts .. => false
  | _ => true

def Program.helper (p : Program) := p.body.any fun x => x.second.helper

namespace Read
open KeyedTable.Read (Reader take text word datum number items)
open KeyedCombine.Read (array flagValue)
open KeyedLike.Read (thrown)

def nat : Reader Nat
  | ⟨.decimal n,_,_⟩::t => do
    guard (decide (n < 2^53))
    return (n,t)
  | _ => none

def labels : Reader (List Text) := fun t => do
  items text .rb 128 (← take [.lb] t)

def push : Reader Text := fun t => do
  let (s,t) ← text (← take [.word "observedOrder",.dot,.word "push",.lp] t)
  return (s,← take [.rp,.semi] t)

def comparison : Reader Datum
  | ⟨.word "if",_,_⟩::⟨.lp,_,_⟩::⟨.word "v",_,_⟩::⟨.equal true false,_,_⟩::t => do
    let (v,t) ← datum t
    return (v,← take [.rp,.lc] t)
  | _ => none

def strictZero : Tokens → Option Tokens
  | ⟨.word "if",_,_⟩::⟨.lp,_,_⟩::⟨.word "index",_,_⟩::⟨.equal true false,_,_⟩::t =>
    take [.decimal 0,.rp,.lc] t
  | _ => none

def hasValue : Reader Reply := fun t => do
  if let some t := thrown t then return (.abrupt,t)
  let t ← take [.word "return"] t
  if let some (yes,t) := flagValue t then return (.yes yes,← take [.semi,.rc] t)
  let (xs,t) ← array t
  if let some t := take [.dot,.word "includes",.lp,.word "v",.rp,.semi,.rc] t then
    return (.includes xs,t)
  let ⟨.equal true true,_,_⟩::t ← take [.dot,.word "indexOf",.lp,.word "v",.rp] t | none
  return (.indexOf xs,← take [.minus,.decimal 1,.semi,.rc] t)

def call (x y : String) : Reader (String × Operation) := fun t => do
  let (out,t) ← word (← take [.word "const"] t)
  guard (out == "combined" || out == "result")
  let (op,t) ← KeyedScan.operation (← take [.eq,.word x,.dot] t)
  return ((out,op),← take [.lp,.word y,.rp,.semi] t)

def boolResult (out : String) : Reader Bool := fun t => do
  let (b,t) ← flagValue (← take [.word "assert",.dot,.word "sameValue",.lp,.word out,.comma] t)
  return (b,← take [.rp,.semi] t)

def compareHead (x : String) (t : Tokens) : Option Tokens :=
  take [.word "assert",.dot,.word "compareArray",.lp,.lb,.word "...",.word x,.rb,.comma] t

def base (x : String) : Reader (List Datum) := fun t => do
  let (xs,t) ← array (← take [.word "const",.word x,.eq,.word "new",.word "Set",.lp] t)
  return (xs,← take [.rp,.semi] t)

end Read
end JsProof.Test262.KeyedEffects
