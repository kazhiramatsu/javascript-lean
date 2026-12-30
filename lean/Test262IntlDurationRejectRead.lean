import ObjectIntlDurationInput
import Test262IntlRejectSyntax

/-!
Read the two explicit entry points and the complete assertion blocks. The mixed-sign cases put a comma expression inside the arrow, so the diagnostic text is evaluated only if the call returns. The two array callbacks use the current option as their computed key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationReject
open Values Objects


open PromiseMethod (take Reader)
open JsProof.Test262.Runtime (Lexeme)
open Intl.Duration (Input Axis Fault)
open Intl.Options (ascii)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlReject.lexAll

inductive Probe where
  | fraction | infinity
  deriving Lean.ToExpr, Repr

def units : List Axis :=
  [.years,.months,.weeks,.days,.hours,.minutes,.seconds,.milliseconds,.microseconds,.nanoseconds]

structure Trial where
  arg : Input
  fault : Fault
  inner : Bool
  deriving Repr, Lean.ToExpr

structure Program where
  parts : Bool
  rows : List Trial
  list : Bool
  deriving Repr, Lean.ToExpr

namespace Read

def table : List Axis → List Lexeme
  | [] => [.rb]
  | [k] => [.str (ascii k.name),.rb]
  | k::ks => [.str (ascii k.name),.comma] ++ table ks

def mode (parts : Bool) := if parts then "formatToParts" else "format"
def arrow : Tokens → Option Tokens
  | ⟨.arrow,false⟩::t => some t
  | _ => none

def start (parts : Bool) : Reader Fault := fun ts => do
  let ⟨.word e,_⟩::t ← take [.word "assert",.dot,.word "throws",.lp] ts | none
  let err ← match e with
    | "TypeError" => some Fault.typeError
    | "RangeError" => some Fault.rangeError
    | _ => none
  let t ← arrow (← take [.comma,.lp,.rp] t)
  return (err,← take [.lc,.word "df",.dot,.word (mode parts),.lp] t)

def number : Reader Objects.Value
  | ⟨.number v,_⟩::t => some (.primitive (.number (.ofNat v)),t)
  | ⟨.minus,_⟩::⟨.number v,_⟩::t => some (.primitive (.number (Number.ofNat v).negate),t)
  | _ => none

def input : Reader Input
  | ⟨.word "undefined",_⟩::t => some (.scalar .undef,t)
  | ⟨.minus,_⟩::⟨.word "#big",_⟩::⟨.number v,false⟩::t =>
    some (.scalar (.primitive (.big (-(Int.ofNat v)))),t)
  | ⟨.minus,_⟩::⟨.number v,_⟩::t =>
    some (.scalar (.primitive (.number (Number.ofNat v).negate)),t)
  | ⟨.lc,_⟩::⟨.rc,_⟩::t => some (.bag [],t)
  | ⟨.lc,_⟩::⟨.word "year",_⟩::⟨.colon,_⟩::t => do
    let (v,t) ← number t
    return (.bag [("year",v)],← take [.rc] t)
  | ⟨.lc,_⟩::⟨.word "years",_⟩::⟨.colon,_⟩::⟨.word "undefined",_⟩::t => do
    return (.bag [("years",.undef)],← take [.rc] t)
  | ⟨.lc,_⟩::⟨.word "hours",_⟩::⟨.colon,_⟩::t => do
    let (h,t) ← number t
    let (m,t) ← number (← take [.comma,.word "minutes",.colon] t)
    return (.bag [("hours",h),("minutes",m)],← take [.rc] t)
  | ⟨.str s,_⟩::t => do
    guard (s = ascii "bad string")
    return (.scalar (.primitive (.text s)),t)
  | ts => do
    let (v,t) ← IntlReject.Read.leaf ts
    return (.scalar v,t)

def trial (parts : Bool) : Reader Trial := fun ts => do
  let (e,t) ← start parts ts
  let (x,t) ← input t
  let t ← take [.rp] t
  if let some (⟨.str _,_⟩::u) := take [.rc,.comma] t then
    return (⟨x,e,false⟩,← take [.rp,.semi] u)
  let ⟨.str _,_⟩::u ← take [.comma] t | none
  return (⟨x,e,true⟩,← take [.rc,.rp,.semi] u)

def series (parts : Bool) : Nat → Reader (List Trial)
  | 0,_ => none
  | n+1,ts => do
    if let some (row,t) := trial parts ts then
      let (rows,t) ← series parts n t
      return (row::rows,t)
    return ([],ts)

def sample (parts : Bool) (probe : Probe) (ts : Tokens) : Option Tokens := do
  let t ← arrow (← take [.word "testOptions",.dot,.word "forEach",.lp,.word "option"] ts)
  let (.rangeError,t) ← start parts (← take [.lc] t) | none
  let t ← take [.lc,.lb,.word "option",.rb,.colon] t
  let t ← match probe with
    | .fraction => take [.tenths 2 5] t
    | .infinity => take [.minus,.word "Infinity"] t
  let ⟨.str _,_⟩::t ← take [.rc,.rp,.rc,.comma] t | none
  take [.rp,.semi,.rc,.rp,.semi] t

def symbol (row : Trial) := match row.arg with
  | .scalar (.symbol _) => true
  | _ => false

def body (parts list : Bool) (ts : Tokens) : Option Program := do
  let (rows,t) ← series parts 20 ts
  guard (!rows.isEmpty && decide (rows.countP symbol ≤ 1))
  let t ← if list then do sample parts .infinity (← sample parts .fraction t) else some t
  let [] := t | none
  return ⟨parts,rows,list⟩

def endBody (list : Bool) (ts : Tokens) : Option Program :=
  Read.body false list ts <|> Read.body true list ts

def optional (t : Tokens) : Option Program :=
  match take ([.word "const",.word "testOptions",.eq,.lb] ++ table units ++ [.semi]) t with
  | none => endBody false t
  | some u => endBody true u

end Read

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "df",.eq,.word "new",.word "Intl",.dot,
    .word "DurationFormat",.lp,.rp,.semi] ts
  Read.optional t
end JsProof.Test262.IntlDurationReject
