import Test262PromiseMethodLex

/-!
Preserve operators, the two literal replacement expressions
and the four calculated tags. Accept diagnostic templates only if
their substitution sequence is present in the current environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRegion
open Values


abbrev Tokens := Runtime.Tokens
namespace Read
abbrev Raw := List Char

def printable (x : Char) :=
  decide (32 ≤ x.toNat ∧ x.toNat < 127) && x != '`' && x != '\\'

def raw : Raw → Option (Raw × Raw)
  | [] => none
  | '`'::rest => some ([],rest)
  | c::cs => do
    guard (printable c)
    let (xs,t) ← raw cs
    return (c::xs,t)

def varName : Raw → Option (Raw × Raw)
  | [] => none
  | '}'::t => some ([],t)
  | x::xs => do
    let (name,rest) ← varName xs
    return (x::name,rest)

def substitutions : Nat → Raw → Option (List Raw)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,'$'::'{'::tail => do
    let (name,t) ← varName tail
    return name::(← substitutions n t)
  | n+1,_::tail => substitutions n tail

def message (xs : Raw) : Option String := do
  if xs = bytes "${bareLanguage}-001" then return "#world"
  if xs = bytes "und-${region}" then return "#control"
  if xs = bytes "${lang1}-${region}" then return "#first"
  if xs = bytes "${lang2}-${region}" then return "#second"
  let names ← substitutions xs.length xs
  if names = [bytes "levels[i].description",bytes "levels[i + 1].description"] then
    return "#adjacent"
  if names = [bytes "locale",bytes "description",bytes "region"] then return "#levels"
  let [name] := names | none
  if name = bytes "language" then return "#language"
  if name = bytes "overrideTag" then return "#overrideTag"
  if name = bytes "subdivisionTag" then return "#subdivisionTag"
  none

def token (line : Bool) (c : Char) (cs : Raw) : Option (Runtime.Lex.Part × Raw) :=
  match c,cs with
  | '<',_ => some (.symbol (.word "<"),cs)
  | '|','|'::t => some (.symbol (.word "||"),t)
  | '/','-'::'.'::'*'::'/'::t => some (.symbol (.word "#region"),t)
  | '/','-'::'u'::'-'::'.'::'*'::'/'::t => some (.symbol (.word "#extension"),t)
  | '`',_ => do
    let (xs,t) ← raw cs
    return (.symbol (.word (← message xs)),t)
  | _,_ => PromiseMethod.extra line c cs

def scan : Nat → Bool → Raw → Option Tokens
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,line,c::cs => do
    let (part,t) ← token line c cs
    return part.emit line (← scan n part.after t)

end Read

def lexAll (body : String) : Result Tokens :=
  match Read.scan (body.utf8ByteSize + 1) false (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported regional preference token"
end JsProof.Test262.IntlRegion
