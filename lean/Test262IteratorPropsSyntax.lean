import Test262IteratorShapeRealm
import Test262IteratorStreamChain
import Test262IntrinsicOwnMaterialize
import Test262GeneratorMetaObserve

/-!
Ordinary Script observations of iterator properties. Dispose is
selected separately and only by the draft-specific source forms.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorProps
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (staticRead hidden iterProto iterCtor)
open IteratorTrace (Cell Memory Response data root)
open IteratorShape (ordinary fromId functionProto)
open GeneratorMeta (Probe ascii)
open IntrinsicOwn (Part)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

inductive Site where
  | constructor | tag
  deriving Repr, DecidableEq, Lean.ToExpr

def Site.key : Site → Key
  | .constructor => GeneratorMeta.key "constructor"
  | .tag => .symbol Symbols.Constant.toStringTag.id

inductive Leaf where
  | primitive (d : Datum)
  | freshObject
  | freshSymbol
  deriving Repr, Lean.ToExpr

structure Inspection where
  part : Part
  typeOf : Bool
  expected : Datum
  deriving Repr, Lean.ToExpr

inductive Trial where
  | callPrimitive (v : Datum) (assigned : Text)
  | callHome (assigned : Text)
  | assignHome (assigned : Text)
  deriving Repr, Lean.ToExpr

inductive Expected where
  | literal (d : Datum)
  | constructor
  deriving Repr, Lean.ToExpr

structure Observation where
  property : Expected
  detached : Expected
  deriving Repr, Lean.ToExpr

structure Write where
  site : Site
  sentinel : Option Text
  first : Observation
  bad : List Trial
  afterTrials : Observation
  afterChild : Observation
  label : Text
  afterOwn : Observation
  deriving Repr, Lean.ToExpr

structure Callback where
  called : Bool
  count : Number
  done : Bool
  expectCalled : Bool
  expectCount : Number
  deriving Repr, Lean.ToExpr

inductive Program where
  | fromFn (q : Probe)
  | method (draft : Bool) (field : Option Text) (q : Probe)
  | callable (draft : Bool) (expected : Text)
  | identity (xs : List Leaf)
  | inspect (site : Site) (claims : List Inspection)
  | write (w : Write)
  | dispose (expected : Datum)
  | calls (w : Callback)
  deriving Repr, Lean.ToExpr

def Program.draft : Program → Bool
  | .method b .. | .callable b _ => b
  | .dispose _ | .calls _ => true
  | _ => false

def Program.property : Program → Bool
  | .fromFn _ | .method .. => true
  | _ => false

namespace Read

open IteratorStream.Read (checkStart)
def parent : List KeyedTable.Read.Atom :=
  [.word "Object",.dot,.word "getPrototypeOf",.lp]
def symbol (name : String) : List KeyedTable.Read.Atom :=
  [.word "Symbol",.dot,.word name]
def expression := parent ++ parent ++ [.lb,.rb,.lb] ++ symbol "iterator" ++
    [.rb,.lp,.rp,.rp,.rp]

def declareProto (mutable : Bool) (t : Tokens) : Option Tokens := do
  let t ← take ([.word (if mutable then "let" else "const"),.word "IteratorPrototype",.eq]
    ++ expression) t
  if let some t := take [.semi] t then return t
  guard (t.head?.any (fun tok => tok.line))
  return t

def slot : Reader Bool := fun t => do
  if let some t := take (symbol "iterator") t then return (false,t)
  return (true,← take (symbol "dispose") t)

def bracket : Reader Bool := fun t => do
  let (draft,t) ← slot (← take [.word "IteratorPrototype",.lb] t)
  return (draft,← take [.rb] t)

def descriptor (t : Tokens) : Option (Site × Tokens) := do
  let t ← take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,
    .word "Iterator",.dot,.word "prototype",.comma] t
  if let some t := take [.str (ascii "constructor"),.rp,.semi] t then return (.constructor,t)
  return (.tag,← take (symbol "toStringTag" ++ [.rp,.semi]) t)

def boolean : Reader Bool := fun t => do
  let (.flag b,t) ← datum t | none
  return (b,t)

def flags (value : Option Datum) (t : Tokens) : Option Probe := do
  let (w,t) ← boolean (← take [.word "writable",.colon] t)
  let (e,t) ← boolean (← take [.comma,.word "enumerable",.colon] t)
  let (c,t) ← boolean (← take [.comma,.word "configurable",.colon] t)
  let [] ← take [.rc,.rp,.semi] ((take [.comma] t).getD t) | none
  return .descriptor value w e c

def verify (t : Tokens) : Option Program := do
  let t ← take [.word "verifyProperty",.lp] t
  if let some t := take [.word "IteratorPrototype",.comma] t then
    let (d,t) ← slot t
    return .method d none (← flags none (← take [.comma,.lc] t))
  let (d,t) ← bracket t
  let (field,t) ← text (← take [.comma] t)
  guard (decide (field = ascii "name" ∨ field = ascii "length"))
  let (v,t) ← datum (← take [.comma,.lc,.word "value",.colon] t)
  return .method d (some field) (← flags (some v) (← take [.comma] t))

def staticMethod (t : Tokens) : Option Program := do
  let t ← take [.word "verifyProperty",.lp,.word "Iterator",.comma,.str (ascii "from"),
    .comma,.lc,.word "value",.colon,.word "Iterator",.dot,.word "from",.comma] t
  return .fromFn (← flags none t)

def inspection : Reader Inspection := fun t => do
  let t ← checkStart t
  let test := take [.word "typeof"] t
  let (x,t) ← word (← take [.word "desc",.dot] (test.getD t))
  let field ← match x with
    | "get" => some Part.getter
    | "set" => some .setter
    | "value" => some .value
    | "writable" => some .writable
    | "enumerable" => some .enumerable
    | "configurable" => some .configurable
    | _ => none
  let (expected,t) ← datum (← take [.comma] t)
  return (⟨field,test.isSome,expected⟩,← take [.rp,.semi] t)

def inspections : Nat → Tokens → Option (List Inspection)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (v,t) ← inspection t
    return v::(← inspections n t)

def inspect (t : Tokens) : Option Program := do
  let (s,t) ← descriptor (← take [.word "let",.word "desc",.eq] t)
  let c::cs ← inspections 12 t | none
  return .inspect s (c::cs)

end Read
end JsProof.Test262.IteratorProps
