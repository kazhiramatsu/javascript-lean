import Test262TemporalTimeDesignatorSyntax

/-!
Only two interpolation forms are usable as assigned values. Message
templates stay apart from both, and their interpolation can refer only
to the current primitive arg binding.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTimeDesignator
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (key V ascii)
open TemporalInvalid (Site Realm Live Fixture Attempt Operand Op text)
open TemporalText (Expect Bound Returned)
open TemporalLeap (Entered Copies)
open TemporalInfinity (Sequence)
open Objects.Temporal.TimeDesignator (Verdict classify classified Derivation)
open TemporalLex (take word string arrow Reader)
open TemporalInvalid.Read (site beginAssert endAssert)

abbrev Tokens := TemporalLex.Tokens

def token : List Char → Option (Nat × List Char)
  | 'T'::'$'::'{'::'s'::'t'::'r'::'i'::'n'::'g'::'}'::'`'::xs => some (5,xs)
  | ' '::'$'::'{'::'s'::'t'::'r'::'i'::'n'::'g'::'}'::'`'::xs => some (6,xs)
  | xs => TemporalInvalid.diagnostic 0 xs

def lexAll (s : String) : JsProof.Result Tokens :=
  match TemporalInvalid.scanWith token (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported time designator token"

namespace Parser

def fixture (ts : Tokens) : Option (Option Fixture × Tokens) := do
  if let some u := take [.word "const"] ts then
    let (name,t) ← word u
    if ["instance","midnight","halfPast"].contains name then
      let (value,t) ← TemporalConstruct.construct (← take [.eq] t)
      return (some ⟨name,value⟩,← take [.semi] t)
  return (none,ts)

def finish (ts : Tokens) : Option Tokens := do
  let t ← TemporalInvalid.message 1 (← take [.comma] ts)
  take [.rp,.semi] t

def result (ts : Tokens) : Option (Expect × Tokens) := do
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp,.word "result"] ts then
    if let some t := take [.dot,.word "epochNanoseconds",.comma] t then
      let (.big n,t) ← TemporalConstruct.literal t | none
      return (.epoch n,← finish t)
    return (.equality true,← finish (← take [.comma,.word "true"] t))
  let (k,t) ← word (← take [.word "TemporalHelpers",.dot] ts)
  let fns : List TemporalHelpers.Helper := [.duration,.dateTime,.time]
  let fn ← fns.find? (fun h => h.name == k)
  let (xs,t) ← TemporalText.Read.many fn.arity (← take [.lp,.word "result"] t)
  return (.helper fn xs,← finish t)

def rejected (b : Option Fixture) (ts : Tokens) : Option (Site × Action × Tokens) := do
  let (block,t) ← beginAssert ts
  let (s,a,t) ← site b t
  return (s,⟨a,.raises⟩,← endAssert block 1 t)

def checked (b : Option Fixture) (ts : Tokens) : Option (Site × Action × Tokens) := do
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp] ts then
    let (s,a,t) ← site b t
    guard (s.op = .compare)
    let t ← take [.comma,.number 0] t
    return (s,⟨a,.check (.sign 0)⟩,← finish t)
  let t ← take [.word "const",.word "result",.eq] ts
  let (s,a,t) ← site b t
  guard (s.op ≠ .compare)
  let (e,t) ← result (← take [.semi] t)
  return (s,⟨a,.check e⟩,t)

def bare (semi : Bool) (b : Option Fixture) (ts : Tokens) :
    Option (Site × Action × Tokens) := do
  let (s,a,t) ← site b ts
  if semi then return (s,⟨a,.completes⟩,← take [.semi] t)
  return (s,⟨a,.completes⟩,t)

def actions (read : Option Fixture → Tokens → Option (Site × Action × Tokens)) (b : Option Fixture)
    (ts : Tokens) : Option (Site × List Action × Tokens) := do
  let (s,a,t) ← read b ts
  if s.op = .compare then
    let .compare true .bound := a.arg | none
    let (u,y,t) ← read b t
    guard (u.op = s.op ∧ u.family = s.family)
    let .compare false .bound := y.arg | none
    return (s,[a,y],t)
  return (s,[a],t)

end Parser

end JsProof.Test262.TemporalTimeDesignator
