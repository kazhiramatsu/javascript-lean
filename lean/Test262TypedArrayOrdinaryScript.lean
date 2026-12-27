import Test262TypedArrayOrdinaryTerms

/-! Direct calls and dense key sweeps. Passing a second callback
parameter and using it as the argument factory are checked together.
An omitted helper filter visits the selected default factories. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.TypedArrayOrdinary.Parser
open TypedArrayBrands (Reader Tokens)
open TypedArrayFamily (Family)
open Values (Datum Text)

structure Keys where
  name : String
  entries : List Text

def entries : Nat → Reader (List Text)
  | 0,_ => none
  | _+1,.text k :: .rb :: .semi :: tail => some ([k],tail)
  | n+1,.text k :: .comma :: xs => do
    let (keys,tail) ← entries n xs
    return (k :: keys,tail)
  | _,_ => none

def prefixKeys (ts : Tokens) : Option (Option Keys × Tokens) := do
  let some (name,.lb :: xs) := TypedArrayDetach.Parser.declaration ts | return (none,ts)
  let (keys,tail) ← entries 8 xs
  return (some ⟨name,keys⟩,tail)

def beginLoop (s : Scope) (keys : Option Keys) (ts : Tokens) : Option (Scope × Tokens) := do
  let some keys := keys | return (s,ts)
  let .word actual :: .dot :: .word "forEach" :: .lp :: .word "function" :: .lp ::
    .word formal :: .rp :: .lc :: tail := ts | none
  guard (actual == keys.name)
  return ({s with keyName := some formal},tail)

def finishLoop (keys : Option Keys) (ts : Tokens) : Option Tokens := do
  let some _ := keys | return ts
  let .rp :: .semi :: .rc :: tail := ts | none
  return tail

def construct (family : Family) (factory : String) (maker : Option String) : Reader (List Datum)
  | .word "new" :: .word name :: .lp :: .rp :: .semi :: tail =>
    if name == factory && maker.isNone then some ([],tail) else none
  | ts => TypedArrayIndex.Parser.ctor family factory maker ts

end JsProof.Test262.TypedArrayOrdinary.Parser
