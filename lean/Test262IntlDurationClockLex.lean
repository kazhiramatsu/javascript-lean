import Test262IntlDurationPatternSyntax

/-!
Read unsigned decimal source literals with numeric separators. Retain the mathematical coefficient until binary64 conversion. A trailing decimal point or a non-decimal spelling is not supported in these scripts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationClock
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Duration (Axis)
abbrev Tokens := Runtime.Tokens

inductive Config where
  | hour (automatic digits : Bool)
  | precise
  deriving Repr, Lean.ToExpr

inductive Operand where
  | decimal (n : Nat)
  | safe
  deriving Repr, Lean.ToExpr

abbrev Fields := List (Axis × Operand)

structure Program where
  config : Config
  values : List Fields
  deriving Repr, Lean.ToExpr

def digits (v : Nat) : List Char → Option (Nat × List Char)
  | [] => some (v,[])
  | '_'::c::cs =>
    if digit c then digits (v*10 + (c.toNat-48)) cs else none
  | c::cs =>
    if digit c then digits (v*10 + (c.toNat-48)) cs
    else if idPart c || c == '.' then none
    else some (v,c::cs)

def numeric (c : Char) (cs : List Char) : Option (Nat × List Char) := do
  guard (c != '0' || !cs.head?.any (fun d => digit d || d == '_'))
  let (n,t) ← digits (c.toNat-48) cs
  guard (n < 10^40)
  return (n,t)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'`'::cs => do
    let t ← IntlDurationPower.consume (bytes "Duration is ${JSON.stringify(duration)}`") cs
    return ⟨.word "#duration",line⟩::(← scan n false t)
  | n+1,line,c::cs => do
    if digit c then
      let (v,t) ← numeric c cs
      return ⟨.number v,line⟩::(← scan n false t)
    else
      let (p,t) ← Runtime.Lex.read false line c cs
      return p.emit line (← scan n p.after t)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 8192 then reject "syntax" "large duration data" else
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported duration data token"
  | some ts => .ok ts
end JsProof.Test262.IntlDurationClock
