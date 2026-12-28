import Test262TemporalTypesRun

/-!
Read closed literal arguments and diagnostics. Allow a template
substitution only for the type of the loop binding, and keep its
marker separate from strings and ordinary identifiers.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalTypes
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

open TemporalLex (Reader word take string family arrow)
abbrev Tokens := TemporalLex.Tokens

def label (scope : Nat) : List Char → Option (Nat × List Char)
  | [] => none
  | '`'::cs => some (scope,cs)
  | '$'::'{'::'t'::'y'::'p'::'e'::'o'::'f'::' '::'v'::'a'::'l'::'u'::'e'::'}'::cs =>
    label 1 cs
  | c::cs =>
    if c != '\\' && c != '$' && c.toNat >= 32 && c.toNat < 127 then label scope cs else none

def lexAll (s : String) : JsProof.Result Tokens :=
  match TemporalInvalid.scanWith (label 0) (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported option argument token"

namespace Read

def sample (ts : Tokens) : Option (Sample × Tokens) := do
  if let some t := take [.word "Symbol",.lp,.rp] ts then return (.fresh,t)
  if let some t := take [.word "Infinity"] ts then return (.basic (.number .posInfinity),t)
  if let some t := take [.word "NaN"] ts then return (.basic (.number .nan),t)
  let (a,t) ← TemporalBrand.Read.scalar ts
  return (.basic a,t)

def samples : Nat → Reader (List Sample)
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    if let some t := take [.rb,.semi] ts then return ([],t)
    let (a,t) ← sample ts
    if let some t := take [.rb,.semi] t then return ([a],t)
    let (rest,t) ← samples fuel (← take [.comma] t)
    return (a::rest,t)

def fieldValue (ts : Tokens) : Option (Atom × Tokens) := do
  if let some t := take [.word "Infinity"] ts then return (.inf,t)
  if let some (s,t) := string ts then return (.text s,t)
  let (.integer z,t) ← TemporalConstruct.literal ts | none
  guard (z ≠ 0 || (take [.minus] ts).isNone)
  return (.int z,t)

def entries (xs : Bag) : Nat → Reader Bag
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    let (name,t) ← word ts
    let k ← part name
    let (a,t) ← fieldValue (← take [.colon] t)
    let acc := (k,a)::xs
    if let some t := take [.rc] t then return (acc,t)
    entries acc fuel (← take [.comma] t)

def literal (ts : Tokens) : Option (Bag × Tokens) := do
  entries [] 24 (← take [.lc] ts)

def leading (ts : Tokens) : Option (Form × Tokens) := do
  if let some t := take [.word "value",.rp] ts then return (.none,t)
  let endArg : List Runtime.Lexeme := [.comma,.word "value",.rp]
  if let some (input,t) := TemporalConstruct.construct ts then
    return (.instanceArg input,← take endArg t)
  if let some (x,t) := string ts then return (.text x,← take endArg t)
  let (a,t) ← literal ts
  if let some t := take endArg t then return (.fields a,t)
  let (b,t) ← literal (← take [.comma] t)
  return (.pair a b,← take endArg t)
end Read

end JsProof.Test262.TemporalTypes
