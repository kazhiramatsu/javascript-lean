import Test262IntlTemporalOverlapSyntax

/-!
Observe comparison polarity and the actual referenced binding. All
seven constructors and precomputed ordinary results are mandatory.
The stored PlainDateTime result is created before its first comparison.
A thrown call is a direct arrow body without a serialization wrapper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalOverlap
open Values (Text Number)
open Objects


open Intl.TemporalOverlap
open IntlTemporalEra (Form)
open Intl.Options (ascii)

open IntlDateFraction (take Reader arrow)

structure Program where
  form : Form
  assertions : List Check
  deriving Repr, DecidableEq, Lean.ToExpr

def message : Tokens → Option Tokens
  | ⟨.comma,_⟩::⟨.str _,_⟩::ts => take [.rp,.semi] ts
  | _ => none

def loadRef (ts : Tokens) : Option (Reference × Tokens) := do
  let ⟨.word key,_⟩::t := ts | none
  if key = ref .wallTime then return (.wallTime,t)
  let s ← (Setting.month::sections).find? (fun s => decide (key = ref (.date s)))
  return (.date s,t)

def compare (m : Form) (s : Setting) (k : Subject) (ts : Tokens) : Option (Check × Tokens) := do
  let bind := s == .long && k == .plain .dateTime
  let ts ← if bind then save m s (name k) .wallTime ts else some ts
  let ⟨.word kind,_⟩::⟨.lp,_⟩::t ← take [.word "assert",.dot] ts | none
  if kind = "throws" then
    guard (!bind)
    let t ← arrow (← take [.word "TypeError",.comma,.lp,.rp] t)
    return (.throws,← message (← invoke m s (name k) false t))
  guard (kind = "sameValue" ∨ kind = "notSameValue")
  let t ← if bind then take [.word (ref .wallTime)] t else invoke m s (name k) true t
  let (identity,t) ← loadRef (← take [.comma] t)
  return (.compare (kind == "sameValue") identity,← message t)

def group (m : Form) (s : Setting) : List Subject → Reader (List Check)
  | [],ts => some ([],ts)
  | k::ks,ts => do
    let (x,t) ← compare m s k ts
    let (xs,t) ← group m s ks t
    return (x::xs,t)

def statements (m : Form) : List Setting → Tokens → Option (List Check)
  | [],[] => some []
  | [],_ => none
  | s::ss,ts => do
    let ts ← if s = .combined then setup m .month ts else some ts
    let (here,t) ← group m s arguments (← setup m s ts)
    return here ++ (← statements m ss t)

def parse (ts : Tokens) : Option Program := do
  let t ← bindings ts
  let m ← mode t
  return ⟨m,← statements m sections t⟩

def verify (p : Program) := decide (p.assertions = predictions)

end JsProof.Test262.IntlTemporalOverlap
