import Test262SmClassMembersSyntax

/-!
Read all assertions, descriptor branches, property spellings, loop arrays and Boolean expectations. No alternate bodies or trailing statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassMembers
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration

inductive Owner where
  | constructor | prototype | instance | legacy
  deriving Lean.ToExpr

structure Probe where
  owner : Owner
  property : Text
  accessor : Option Bool
  deriving Lean.ToExpr

abbrev Test := Probe × Text
structure Group where
  queries : List Probe
  expected : Bool
  deriving Lean.ToExpr

inductive Program where
  | names (definition : Definition) (checks : List Test)
  | prototypes (definition : Definition) (first second : Group)
  deriving Lean.ToExpr

def onClass (t : Tokens) : Option (Owner × Tokens) := do
  let t ← take [.word "TestClass"] t
  if let some u := take [.dot,.word "prototype"] t then return (.prototype,u)
  pure (.constructor,t)

def testKey (t : Tokens) : Option (Text × Tokens) := do
  if let some u := take [.dot] t then
    let ⟨.word x,_⟩::u := u | none
    guard (x ≠ "#?" ∧ x ≠ "#...")
    return (ascii x,u)
  let (i,u) ← number (← take [.lb] t)
  let x ← digit i
  pure (ascii x,← take [.rb] u)

def probeName (t : Tokens) : Option (Probe × Tokens) := do
  if let some u := take [.word "name",.lp] t then
    let (o,u) ← onClass u
    let (k,u) ← textToken (← take [.comma] u)
    let (b,u) ← AsyncFromSync.booleanToken (← take [.comma] u)
    return (⟨o,k,some b⟩,← take [.rp] u)
  let (o,u) ← onClass t
  let (k,u) ← testKey u
  pure (⟨o,k,none⟩,← take [.dot,.word "name"] u)

def checks : Nat → Tokens → Option (List Test × Tokens)
  | 0,t => some ([],t)
  | n+1,t => do
    let (q,u) ← probeName (← same t)
    let (s,u) ← textToken (← take [.comma] u)
    let (xs,u) ← checks n (← endCheck u)
    pure ((q,s)::xs,u)

def descPrefix := [Lexeme.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp]

def names (d : Definition) (t : Tokens) : Option Program := do
  let t ← take [.word "function",.word "name",.lp,.word "obj",.comma,.word "property",
    .comma,.word "get",.rp,.lc,.word "let",.word "desc",.eq] t
  let t ← take [.word "obj",.comma,.word "property",.rp,.semi,.word "return"] (← take descPrefix t)
  let t ← take [.lp,.word "get",choice,.word "desc",.dot,.word "get",.colon,.word "desc",.dot,
    .word "set",.rp,.dot,.word "name"] (← tight t)
  let (qs,[]) ← checks 12 (← take [.rc] (← finish t)) | none
  pure (.names d qs)

def descriptorTarget (t : Tokens) : Option (Owner × Tokens) := do
  if let some u := take [.word "test",.dot,.word "__proto__"] t then return (.legacy,u)
  onClass t

def accessor : Tokens → Option (Bool × Tokens)
  | ⟨.word x,_⟩::t => do
    guard (x = "get" ∨ x = "set")
    pure (decide (x = "get"),t)
  | _ => none

def probeProto (t : Tokens) : Option (Probe × Tokens) := do
  if let some u := take descPrefix t then
    let (o,u) ← descriptorTarget u
    let (k,u) ← textToken (← take [.comma] u)
    let (b,u) ← accessor (← take [.rp,.dot] u)
    return (⟨o,k,some b⟩,u)
  if let some u := take [.word "test"] t then
    let (k,u) ← testKey u
    return (⟨.instance,k,none⟩,u)
  let (o,u) ← onClass t
  let (k,u) ← testKey u
  pure (⟨o,k,none⟩,u)

def queries : Nat → Tokens → Option (List Probe × Tokens)
  | 0,t => do pure ([],← take [.rb] t)
  | n+1,t => do
    let (q,u) ← probeProto t
    if let some v := take [.rb] u then
      guard (n = 0)
      return ([q],v)
    let (xs,v) ← queries n (← take [.comma] u)
    pure (q::xs,v)

def group (id : String) (n : Nat) (t : Tokens) : Option (Group × Tokens) := do
  let (qs,u) ← queries n (← take [.word "var",.word id,.eq,.lb] t)
  let u ← take [.word "for",.lp,.word "var",.word "fun",.word "of",.word id,.rp,.lc] (← finish u)
  let (b,u) ← AsyncFromSync.booleanToken (← take [.word "fun",.dot,.word "hasOwnProperty",.lp,
    .str (ascii "prototype"),.rp,.comma] (← same u))
  pure (⟨qs,b⟩,← take [.rc] (← endCheck u))

def prototypes (d : Definition) (t : Tokens) : Option Program := do
  let t ← finish (← take [.word "var",.word "test",.eq,.word "new",.word "TestClass",.lp,.rp] t)
  let (a,t) ← group "hasPrototype" 3 t
  let (b,[]) ← group "hasNoPrototype" 6 t | none
  pure (.prototypes d a b)

def parse (t : Tokens) : Option Program := do
  let (d,t) ← definition (← take [.word "class",.word "TestClass"] t)
  guard (d.ctor = none ∨ d.ctor = some .empty)
  guard (d.entries.all (fun e => decide (e.code = .empty)))
  names d t <|> prototypes d t

end JsProof.Test262.SmClassMembers
