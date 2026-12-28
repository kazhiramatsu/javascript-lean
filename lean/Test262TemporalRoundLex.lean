import Test262TemporalRoundProgram

/-!
The table binders include the micro sign U+00B5. Match its UTF-8
bytes as one letter. Leave visually similar Greek mu and any non-ASCII
template expression outside this grammar. Preserve line restrictions
on the arrow, and decimal separators inside BigInt literals.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.TemporalRound
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open TemporalOptions (Clean Visible fieldKey)
open TemporalConstruct (Input Literal)
open Rounding (Mode)
open GeneratorMeta (V key ascii unpack guarded)
open Values (Text)

abbrev Tokens := TemporalLex.Tokens
open TemporalLex (take word string arrow Reader)
open TemporalInfinity (mark template)

def micro (c : Char) (cs : List Char) : Option (String × List Char) := do
  let (label,xs) := if c = 'p' then ("#pMicro",cs) else
    if c = 'n' then ("#nMicro",cs) else ("#micro",c::cs)
  let a::b::'s'::t := xs | none
  guard (a.toNat = 194 ∧ b.toNat = 181)
  return (label,t)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'`'::cs => do
    let (s,t) ← template [] cs
    return ⟨.js (.word (mark s)),line⟩ :: (← scan fuel false t)
  | fuel+1,line,c::cs => do
    if let some (s,t) := micro c cs then
      return ⟨.js (.word s),line⟩ :: (← scan fuel false t)
    if let some (n,t) := TemporalInvalid.big c cs then
      return ⟨.big n,line⟩ :: (← scan fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Temporal rounding token"

namespace Parser
open TemporalText.Read (expected)

def tailFields : Nat → Reader (List Literal)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb] ts then return ([],t)
    let (v,t) ← expected (← take [.comma] ts)
    let (vs,t) ← tailFields n t
    return (v::vs,t)

def fields (ts : Tokens) : Option (List Literal × Tokens) := do
  let (v,t) ← expected (← take [.lb] ts)
  let (vs,t) ← tailFields 10 t
  return (v::vs,t)

def target (ts : Tokens) : Option (Expect × Tokens) := do
  if let some (.big n,t) := expected ts then return (.epoch n,t)
  let (xs,t) ← fields ts
  return (.fields xs,t)

def row (ts : Tokens) : Option (Row × Tokens) := do
  let (unit,t) ← string (← take [.lb] ts)
  let (x,t) ← target (← take [.comma] t)
  return (⟨unit,x⟩,← take [.rb] t)

def rows : Nat → Reader (List Row)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb,.semi] ts then return ([],t)
    let (x,t) ← row ts
    if let some t := take [.rb,.semi] t then return ([x],t)
    let (xs,t) ← rows n (← take [.comma] t)
    return (x::xs,t)

end Parser

end JsProof.Test262.TemporalRound
