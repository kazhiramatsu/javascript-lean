import Test262TemporalAccessorSyntax

/-!
Preserve the distinction between a Number and a BigInt. Permit a
separator only between digits and reject obsolete leading-zero forms.
An optional typeof assertion performs a second read of the same binding.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAccessor
open Objects Objects.Temporal
open Projection (Scalar)
open Objects.Temporal.Options (ascii)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key str)
open Values (Text Number)

open TemporalLex (Atom Reader take word family string endTest)

def finishNumber (n : Nat) (t : List Char) : Option (Atom × List Char) := do
  if let 'n'::rest := t then
    guard (!rest.head?.any idPart)
    return (.big n,rest)
  guard (!t.head?.any idPart)
  return (.js (.number n),t)

def tailNumber (n : Nat) : List Char → Option (Atom × List Char)
  | '_'::d::cs => if digit d then tailNumber (n*10+d.toNat-48) cs else none
  | d::cs => if digit d then tailNumber (n*10+d.toNat-48) cs else finishNumber n (d::cs)
  | [] => finishNumber n []

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    if digit c then
      let (k,t) ← if c = '0' then finishNumber 0 cs else tailNumber (c.toNat-48) cs
      return ⟨k,line⟩ :: (← scan fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Temporal accessor token"

namespace Parse

def construct (ts : Tokens) : Option (Source × Tokens) := do
  let (x,t) ← TemporalConstruct.construct ts
  return (.construct x,t)

def factory (ts : Tokens) : Option (Source × Tokens) := do
  let (f,t) ← family ts
  let (s,t) ← string (← take [.dot,.word "from",.lp] t)
  return (.fromISO f s,← take [.rp] t)

def source (ts : Tokens) := construct ts <|> factory ts

def wrapped (ts : Tokens) : Option (Source × Tokens) := do
  if let some t := take [.lp] ts then
    let (x,t) ← source t
    return (x,← take [.rp] t)
  source ts

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def left (ts : Tokens) : Option (Option String × Source × Tokens) := do
  if let some t := take [.word "const"] ts then
    let (x,t) ← word t
    guard (Realm.available x)
    let (v,t) ← wrapped (← take [.eq] t)
    let t ← same (← take [.semi] t)
    return (some x,v,← take [.word x] t)
  let (v,t) ← wrapped (← same ts)
  return (none,v,t)

def expected (ts : Tokens) : Option (Scalar × Tokens) := do
  if let some t := take [.word "true"] ts then return (.flag true,t)
  if let some t := take [.word "false"] ts then return (.flag false,t)
  let (e,t) ← TemporalText.Read.expected ts
  let x := match e with
    | .integer n => Scalar.integer n
    | .big n => .big n
    | .text s => .text s
    | .missing => .missing
  return (x,t)

def row (ts : Tokens) : Option (Row × Tokens) := do
  let (binding,input,t) ← left ts
  let (k,t) ← word (← take [.dot] t)
  let (e,t) ← expected (← take [.comma] t)
  let t ← endTest t
  if let some x := binding then
    if let some u := same t then
      if let some u := take [.word "typeof",.word x,.dot,.word k,.comma] u then
        let (name,rest) ← string u
        return (⟨binding,input,k,e,some name⟩,← endTest rest)
  return (⟨binding,input,k,e,none⟩,t)

def rows : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (r,t) ← row ts
    return r :: (← rows fuel t)

end Parse

def parse (ts : Tokens) : Option Program := do
  let (r,t) ← Parse.row ts
  return ⟨r,← Parse.rows 63 t⟩

end JsProof.Test262.TemporalAccessor
