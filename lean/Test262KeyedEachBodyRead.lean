import Test262KeyedEachSyntax

/-!
Explicit formal patterns prevent shadowing. References to a parameter
are admitted only in closures that bind it. Mutations in a conditional
have literal arguments. Callback-local var expect never escapes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry)

namespace Read
open KeyedTable.Read (take word name label kind leaf Reader datum)

def oneOf (names : List String) : Reader String := fun t => do
  let (x,t) ← word t
  guard (names.contains x)
  return (x,t)

def params : Reader Params := fun t => do
  if let some t := take [.word "_",.arrow,.lc] t then return (.arrow,t)
  let t ← take [.word "function",.lp] t
  if let some t := take [.rp,.lc] t then return (.empty,t)
  let t ← take [.word "value"] t
  if let some t := take [.rp,.lc] t then return (.one,t)
  if let some t := take [.comma,.word "key",.rp,.lc] t then return (.pair,t)
  if let some t := take [.comma,.word "key",.comma,.word "thisArg",.rp,.lc] t then return (.triple,t)
  return (.set,← take [.comma,.word "entry",.comma,.word "set",.rp,.lc] t)

def hasValue (p : Params) := [Params.one,.pair,.triple,.set].contains p

def append (p : Params) : Reader Inner := fun t => do
  if let some t := take [.word "_this",.dot,.word "push",.lp,.word "this",.rp,.semi] t then
    return (.record .receiver,t)
  guard (hasValue p)
  let t ← take [.word "results",.dot,.word "push",.lp] t
  if let some t := take [.word "value",.rp,.semi] t then return (.record .value,t)
  guard (decide (p = .pair ∨ p = .triple))
  let t ← take [.lc,.word "value",.colon,.word "value",.comma,.word "key",.colon,.word "key"] t
  if let some t := take [.rc,.rp,.semi] t then return (.record .pair,t)
  guard (decide (p = .triple))
  return (.record .triple,← take [.comma,.word "thisArg",.colon,.word "thisArg",.rc,.rp,.semi] t)

def reference (p : Params) : Reader ValueRef := fun t => do
  if let some t := take [.word "this"] t then return (.receiver,t)
  if let some t := take [.word "value"] t then
    guard (hasValue p)
    return (.value,t)
  guard (decide (p = .set))
  if let some t := take [.word "entry"] t then return (.entry,t)
  return (.owner,← take [.word "set"] t)

def expected (p : Params) : Reader Expect := fun t => do
  if let some t := take [.word "expect"] t then return (.localVar,t)
  if let some t := take [.word "expects",.dot,.word "shift",.lp,.rp] t then return (.shift,t)
  if let some t := take [.word "undefined"] t then return (.undef,t)
  let (x,t) ← oneOf ["s","map","thisArg","globalObject","expectedThis","usurper"] t
  guard (!(p == .triple && x == "thisArg"))
  return (.outer x,t)

def compare (p : Params) : Reader Inner := fun t => do
  let (which,t) ← oneOf ["sameValue","notSameValue"] (← take [.word "assert",.dot] t)
  let (ref,t) ← reference p (← take [.lp] t)
  let (exp,t) ← expected p (← take [.comma] t)
  return (.compare (which == "sameValue") ref exp,← take [.semi] (← label t))

def edit (p : Params) : Reader Edit := fun t => do
  let (x,t) ← oneOf ["map","set"] t
  guard (x == "map" || p == .set)
  let (op,t) ← KeyedTable.Read.call t
  guard (op.explicitThis.isNone && [Keyed.Method.add,.delete,.set,.clear].contains op.method)
  guard (op.args.all fun | .literal _ => true | _ => false)
  return (⟨if x == "map" then .external else .param,op⟩,← take [.semi] t)

def edits (p : Params) : Nat → Reader (List Edit)
  | 0 => fun _ => none
  | n+1 => fun t => do
    if let some t := take [.rc] t then return ([],t)
    let (e,t) ← edit p t
    let (es,t) ← edits p n t
    return (e::es,t)

def update (p : Params) : Reader Inner := fun t => do
  let (x,t) ← oneOf ["count","value"] (← take [.word "if",.lp] t)
  guard (x == "count" || hasValue p)
  let ⟨.equal true false,_,_⟩::t := t | none
  let (d,t) ← datum t
  let (es,t) ← edits p 8 (← take [.rp,.lc] t)
  return (.update (if x == "count" then .count else .value) d es,t)

def fault : Reader Fault
  | ⟨.word "Test262Error",_,_⟩::t => some (.test,t)
  | ⟨.word "Error",_,_⟩::t => some (.error,t)
  | ⟨.word "TypeError",_,_⟩::t => some (.typeError,t)
  | _ => none

def step (p : Params) : Reader Inner := fun t => do
  if let some t := take [.word "return",.word "true",.semi] t then return (.returnTrue,t)
  if let some t := take [.word "throw",.word "new"] t then
    let (err,t) ← fault t
    return (.raises err,← take [.lp,.rp,.semi] t)
  if let some (x,t) := oneOf ["count","counter"] t then
    return (.increment x,← take [.next,.semi] t)
  if let some t := take [.word "var",.word "expect",.eq,.word "expects",.dot,
      .word "shift",.lp,.rp,.semi] t then return (.localShift,t)
  append p t <|> compare p t <|> update p t

def body (p : Params) : Nat → Reader (List Inner)
  | 0 => fun _ => none
  | n+1 => fun t => do
    if let some t := take [.rc] t then return ([],t)
    let (x,t) ← step p t
    let (xs,t) ← body p n t
    return (x::xs,t)

def closure : Reader Closure := fun t => do
  let (p,t) ← params t
  let (xs,t) ← body p 24 t
  return (⟨p,xs⟩,t)

end Read
end JsProof.Test262.KeyedEach
