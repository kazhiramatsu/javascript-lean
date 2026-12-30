import Test262PromiseMethodLex

/-!
One contiguous two-decimal literal, dedicated operators, and
ASCII templates. Templates are not converted into ordinary JS strings.
The reader must validate every interpolation even in skipped defaults.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelativePhrases
open Values


abbrev Tokens := Runtime.Tokens

namespace Read
abbrev Raw := List Char
def template : Raw → Option (Text × Raw)
  | [] => none
  | '`'::t => some ([],t)
  | c::cs => do
    guard (32 ≤ c.toNat ∧ c.toNat < 127 ∧ c ≠ '\\')
    let (s,t) ← template cs
    return (c.toNat::s,t)

def extra (line : Bool) (c : Char) (cs : Raw) : Option (Runtime.Lex.Part × Raw) :=
  match c,cs with
  | '<','!'::_ => none
  | '<',t => some (.symbol (.word "<"),t)
  | '?',t => some (.symbol (.word "?"),t)
  | '|','|'::t => some (.symbol (.word "||"),t)
  | '1','2'::'3'::'4'::'5'::'6'::'.'::'7'::'8'::t =>
    some (.symbol (.word "#fraction"),t)
  | _,_ => PromiseMethod.extra line c cs

def scan : Nat → Bool → Raw → Option Tokens
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,line,'`'::cs => do
    let (s,t) ← template cs
    return ⟨.word "#template",line⟩::⟨.str s,false⟩::(← scan n false t)
  | n+1,line,c::cs => do
    let (part,t) ← extra line c cs
    return part.emit line (← scan n part.after t)

end Read

def lexAll (body : String) : Result Tokens :=
  match Read.scan (body.utf8ByteSize+1) false (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported relative-time template token"
end JsProof.Test262.IntlRelativePhrases
