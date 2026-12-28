import Test262IteratorStreamInvoke

/-!
Abstract Iterator constructors, direct and inherited methods,
and the restricted forms of arguments observed by new.
A computed constructor is resolved on the class object itself
when the base is an anonymous class expression.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Cell Memory Response data root)
open IteratorStream (Env)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

inductive Entry where
  | prototype (method : Method)
  | fromFn
  deriving Repr, Lean.ToExpr

inductive Base where
  | generator
  | inherited
  | prototype
  | global
  deriving Repr, Lean.ToExpr

inductive Arguments where
  | empty
  | limit (n : Number)
  | arrow (rhs : IteratorStream.End) (seed : Option Datum)
  | generate
  deriving Repr, Lean.ToExpr

inductive Command where
  | defineGenerator (iter : Bool)
  | declareClass
  | attempt (construct : Bool)
  | rejectMember (base : Base) (entry : Entry) (args : Arguments)
  | prototype (entry : Entry)
  | subclass (own expected : Bool)
  | result (method : Method) (args : Arguments)
  deriving Repr, Lean.ToExpr

structure Program where
  body : List Command
  deriving Repr, Lean.ToExpr

namespace Read

def entry : Reader Entry := fun t => do
  let (name,t) ← word (← take [.dot] t)
  if name == "from" then return (.fromFn,t)
  return (.prototype (← Method.ofName name),t)

def location : Reader Base := fun t => do
  if let some t := take [.word "iter"] t then return (.generator,t)
  if let some t := take [.word "class",.word "extends",.word "Iterator",.lc,.rc] t then
    return (.inherited,t)
  let t ← take [.word "Iterator"] t
  if let some t := take [.dot,.word "prototype"] t then return (.prototype,t)
  return (.global,t)

def rhs : Reader IteratorStream.End := fun t => do
  if let some t := take [.lc,.rc] t then return (.pass,t)
  if let some t := take [.lb,.rb] t then return (.give (.many []),t)
  let (v,t) ← datum t
  return (.give (.single (.literal v)),t)

def args : Reader Arguments := fun t => do
  let t ← take [.lp] t
  if let some t := take [.rp] t then return (.empty,t)
  if let some t := take [.word "g",.lp,.rp,.rp] t then return (.generate,t)
  if let some t := take [.lp,.rp,.arrow] t then
    let (v,t) ← rhs t
    if let some t := take [.comma] t then
      let (d,t) ← datum t
      return (.arrow v (some d),← take [.rp] t)
    return (.arrow v none,← take [.rp] t)
  let (n,t) ← KeyedTable.Read.number t
  return (.limit n,← take [.rp] t)

def finish (t : Tokens) : Option Tokens := do
  if let some t := take [.comma] t then
    let (_,t) ← text t
    return ← take [.rp,.semi] t
  take [.rp,.semi] t

def attempt : Reader Command := fun t => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .lp,.rp,.arrow,.lc] t
  let made := take [.word "new"] t
  let t := made.getD t
  if let some t := take [.word "Iterator",.lp,.rp,.semi,.rc] t then
    return (.attempt made.isSome,← finish t)
  guard made.isSome
  let (b,t) ← location t
  let (e,t) ← entry t
  let (a,t) ← args t
  return (.rejectMember b e a,← finish (← take [.semi,.rc] t))

def prototype : Reader Command := fun t => do
  let t ← IteratorStream.Read.checkStart t
  let t ← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "Iterator"] t
  let isProto := take [.dot,.word "prototype"] t
  let (e,t) ← entry (isProto.getD t)
  match e with
  | .prototype _ => guard isProto.isSome
  | .fromFn => guard isProto.isNone
  return (.prototype e,← finish (← take [.rp,.comma,.word "Function",.dot,.word "prototype"] t))

def result : Reader Command := fun t => do
  let t ← take [.word "assert",.lp,.lp,.word "function",.word "*",.lp,.rp,
    .lc,.rc,.rp,.lp,.rp] t
  let (.prototype m,t) ← entry t | none
  let (a,t) ← args t
  guard m.suspends
  return (.result m a,← finish (← take [.word "instanceof",.word "Iterator"] t))

def subclass : Reader Command := fun t => do
  let t ← take [.word "new",.word "SubIterator",.lp,.rp,.word "instanceof"]
    (← IteratorStream.Read.checkStart t)
  let (k,t) ← word t
  guard (k == "Iterator" || k == "SubIterator")
  let (.flag v,t) ← datum (← take [.comma] t) | none
  return (.subclass (k == "SubIterator") v,← finish t)

def check : Reader Command := fun t => attempt t <|> prototype t <|> result t <|> subclass t

def checks : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (c,t) ← check t
    return c::(← checks n t)

def declare (t : Tokens) : List Command × Tokens := Id.run do
  if let some t := take [.word "function",.word "*",.word "g",.lp,.rp,.lc,.rc] t then
    let init := take [.word "let",.word "iter",.eq,.word "g",.lp,.rp,.semi] t
    return ([.defineGenerator init.isSome],init.getD t)
  if let some t := take [.word "class",.word "SubIterator",.word "extends",
      .word "Iterator",.lc,.rc] t then return ([.declareClass],t)
  return ([],t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (head,t) := Read.declare ts
  let x::xs ← Read.checks 8 t | none
  return ⟨head ++ x::xs⟩
end JsProof.Test262.IteratorShape
