import Test262PromiseDictionaryRecordsSyntax

/-!
All successful readers consume the full Script. Preserve the actual method and callback argument binding. Whether compareArray is needed follows from the parsed tests.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryRecords
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)
namespace Read
open PromiseMethod (take sameLine)
open PromiseDictionary.Read (invoke startAsync)

def inherited (ts : Tokens) : Option (Origin × List Field × Tokens) := do
  let t ← take [.word "var",.word "proto",.eq,.lc,.word "inherited",.colon] ts
  let (base,t) ← immediate t
  let t ← take [.rc,.semi,.word "var",.word "input",.eq,.word "Object",.dot,
    .word "create",.lp,.word "proto",.rp,.semi,.word "input",.dot,.word "own",.eq] t
  let (own,t) ← immediate t
  return (.inherited base,[.assign (key "own") own],← take [.semi] t)

def function (t : Tokens) : Option (Origin × List Field × Tokens) := do
  let t ← take [.word "function",.word "fn",.lp,.rp,.lc,.rc,.word "fn",.dot,.word "key",.eq] t
  let (v,t) ← immediate t
  return (.function,[.assign (key "key") v],← take [.semi] t)

def object (ts : Tokens) : Option (Origin × List Field × Tokens) := do
  let t ← take [.word "var",.word "input",.eq] ts
  let bare := take [.word "Object",.dot,.word "create",.lp,.word "null",.rp] t
  let (entries,t) ← if let some t := bare then some ([],t) else literal t
  let t ← take [.semi] t
  let (assigned,t) ← if let some t := take [.word "input",.lb,.word "sym",.rb,.eq] t then do
    let (v,t) ← immediate t
    pure ([Field.assign (.symbol 0) v],← take [.semi] t)
    else some ([],t)
  let (xs,t) ← extras 5 t
  let kind := if bare.isSome then Origin.bare else Origin.literal
  return (kind,entries ++ assigned ++ xs,t)

def proxy (ts : Tokens) : Option (Origin × List Field × Tokens) := do
  let t ← take [.word "var",.word "input",.eq,.word "new",.word "Proxy",.lp] ts
  let (xs,t) ← literal t
  let t ← take [.comma,.lc,.word "getOwnPropertyDescriptor",.colon,
    .word "function",.lp,.rp,.lc,.word "return"] t
  guard (sameLine t)
  let t ← take [.word "undefined",.semi,.rc,.rc,.rp,.semi] t
  return (.proxy,xs,t)

def declared (ts : Tokens) : Option (Variant × Source × Tokens) := do
  let (names,t) ← locals ts
  let (origin,items,t) ← inherited t <|> function t <|> object t <|> proxy t
  let (op,t) ← invoke (← startAsync t)
  let arg := match origin with
    | .function => "fn"
    | _ => "input"
  return (op,⟨names,origin,items⟩,← take [.word arg,.rp] t)

def direct (ts : Tokens) : Option (Variant × Source × Tokens) := do
  let (names,t) ← locals ts
  let (op,t) ← invoke (← startAsync t)
  let (items,t) ← literal t
  return (op,⟨names,.literal,items⟩,← take [.rp] t)

def start (ts : Tokens) : Option (Variant × Source × String × Tokens) := do
  let (op,source,t) ← declared ts <|> direct ts
  let ⟨.word name,_⟩::t ← take [.dot,.word "then",.lp,.word "function",.lp] t | none
  guard (name = "result" ∨ name = "settled")
  return (op,source,name,← take [.rp,.lc] t)

def finish := take [.rc,.rp,.semi,.rc,.rp,.semi]

end Read

def parse (ts : Tokens) : Option Program := do
  let (op,source,name,t) ← Read.start ts
  let (tests,t) ← PromiseDictionary.Check.Read.checks name 20 t
  let .same (.parent none) (.scalar .null)::_ := tests | none
  let [] ← Read.finish t | none
  return ⟨op,source,tests⟩

def Program.compare (p : Program) := p.tests.any fun x =>
  match x with
  | .order .. => true
  | _ => false
end JsProof.Test262.PromiseDictionaryRecords
