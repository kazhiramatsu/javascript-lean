import Test262TemporalPrimitiveOptionsSyntax

/-!
Resolve each name to its declaration. A shared bound bag is distinct
from an expression that allocates an object per call. The misspelled
clock property is retained as written.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrimitiveOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open TemporalTypes (TypeErrorInfo Global Clean Bag Stored Sample Attempt Context Available Walk)
open TemporalInvalid (Site New)
open TemporalTypes (wrong parameter)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

inductive Fixed where
  | one (x : Source)
  | pair (x y : Source)
  | fields (b : Bag)
  | clock
  | mixed (b : Bag) (z : Text) (input : Input)

def Source.family : Source → Family
  | .construct _ x => x.family
  | .fromText _ f _ => f

def sample (ts : Tokens) : Option (Sample × Tokens) := do
  if let some t := take [.word "Symbol",.lp] ts then
    let (_,t) ← string t
    return (.fresh,← take [.rp] t)
  let (d,t) ← TemporalBrand.Read.scalar ts
  return (.basic d,t)

def samples : Nat → Reader (List Sample)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let (x,t) ← sample ts
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← samples n (← take [.comma] t)
    return (x::xs,t)

def named (id : String) (ts : Tokens) : Option (List Sample × Tokens) := do
  let (xs,t) ← samples 16 (← take [.word "const",.word id,.eq,.lb] ts)
  return (xs,← take [.semi] t)

def source (ts : Tokens) : Option (Source × Tokens) := do
  let (id,t) ← word (← take [.word "const"] ts)
  guard (["jan31","feb20","feb21","datetime","instance","one","ym","time","plainTime"].contains id)
  let t ← take [.eq] t
  if let some (input,t) := TemporalConstruct.construct t then
    return (.construct id input,← take [.semi] t)
  let (f,t) ← TemporalLex.family t
  let (src,t) ← string (← take [.dot,.word "from",.lp] t)
  return (.fromText id f src,← take [.rp,.semi] t)

def fixed (ts : Tokens) : Option (Fixed × Tokens) := do
  if let some t := take [.word "const",.word "fields",.eq] ts then
    let (b,t) ← TemporalTypes.Read.literal t
    return (.fields b,← take [.semi] t)
  if let some t := take [.word "const",.word "items",.eq,.lb] ts then
    let (b,t) ← TemporalTypes.Read.literal t
    let (z,t) ← string (← take [.comma] t)
    let (input,t) ← TemporalConstruct.construct (← take [.comma] t)
    return (.mixed b z input,← take [.comma,.rb,.semi] t)
  let (x,t) ← source ts
  if let some (y,t) := source t then
    guard (x.name ≠ y.name)
    return (.pair x y,t)
  return (.one x,t)

def member (id : String) (ts : Tokens) : Option (TemporalInvalid.Op × Tokens) := do
  let (method,t) ← word (← take [.word id,.dot] ts)
  return (← TemporalTypes.Read.op method,← take [.lp] t)

def data (p : Fixed) (arg : String) (ts : Tokens) : Option (Site × Plan × Tokens) := do
  let last := [Runtime.Lexeme.comma,.word arg,.rp]
  match p with
  | .one x =>
    let (op,t) ← member x.name ts
    if let some t := take [.word arg,.rp] t then
      return (⟨x.family,op⟩,.single x .none,t)
    let (bag,t) ← TemporalTypes.Read.literal t
    return (⟨x.family,op⟩,.single x (.fields bag),← take last t)
  | .pair x y =>
    let rev := (take [.word y.name] ts).isSome
    let (op,t) ← member (if rev then y.name else x.name) ts
    let t ← take [.word (if rev then x.name else y.name)] t
    return (⟨x.family,op⟩,.pair x y rev,← take last t)
  | .fields xs =>
    let t ← take [.word "Temporal",.dot,.word "PlainMonthDay",.dot,.word "from",.lp,.word "fields"] ts
    return (⟨.monthDay,.fromString⟩,.fields xs,← take last t)
  | .clock =>
    let t ← take [.word "Temporal",.dot,.word "PlainTime",.dot,.word "from",.lp,.lc,.word "hours",
      .colon] ts
    let (.integer n,t) ← TemporalConstruct.literal t | none
    return (⟨.time,.fromString⟩,.hours n,← take last (← take [.rc] t))
  | .mixed b z input =>
    let t ← take [.word "Temporal",.dot,.word "PlainYearMonth",.dot,.word "from",.lp,.word "item"] ts
    return (⟨.yearMonth,.fromString⟩,.mixed b z input,← take last t)

end JsProof.Test262.TemporalPrimitiveOptions
