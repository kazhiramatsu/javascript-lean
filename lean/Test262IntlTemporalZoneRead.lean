import Test262IntlTemporalZoneExpected

/-!
Resolve immutable locals, constructor arguments and result references.
Only a complete sequence for a single formatter method is admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalZone
open Values (Text Number)
open Objects


open Intl.TemporalZone
open Intl.DatePlain (Shape)
open Intl.Options (ascii)
open Intl.NumberSpan (Item Origin)
open IntlTemporalEra (Form)

open IntlDateFraction (take)
open IntlTemporalStyle (literals)

def label : Shape → String
  | .date => "date"
  | .dateTime => "datetime"
  | .time => "time"
  | .monthDay => "monthDay"
  | .yearMonth => "month"

def suffix (r : Bool) (s : Shape) (b : Bool) :=
  if r || s = .dateTime || s = .time then (if b then "2" else "1") else ""

def name (r : Bool) (s : Shape) (b : Bool) := label s ++ suffix r s b
def result (r : Bool) (p : Point) :=
  label p.shape ++ "Result" ++ if r then "" else suffix r p.shape p.second

def localValue (r : Bool) (s : Shape) (b : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word (name r s b),.eq,.word "new",.word "Temporal",
    .dot,.word s.family.name,.lp] ts
  take [.rp,.semi] (← literals (args s b) t)

def statement (m : Form) (p : Point) (ts : Tokens) : Option (Expected × Tokens) := do
  let t ← localValue m.range p.shape p.second ts
  let t ← if m.range then localValue true p.shape true t else some t
  let out := result m.range p
  let t ← take [.word "const",.word out,.eq,.word "formatter",.dot,.word m.method,.lp,
    .word (name m.range p.shape p.second)] t
  let t ← if m.range then take [.comma,.word (name true p.shape true)] t else some t
  let t ← take [.rp,.semi,.word "assert",.dot,.word (if m.parts then "deepEqual" else "sameValue"),
    .lp,.word out,.comma] t
  let (e,t) ← expected m t
  let ⟨.str _,_⟩::t ← take [.comma] t | none
  return (e,← take [.rp,.semi] t)

def readAll (m : Form) : List Point → Tokens → Option (List Expected)
  | [],[] => some []
  | [],_ => none
  | x::xs,t => do
    let (e,t) ← statement m x t
    return e :: (← readAll m xs t)

def parseAs (r : Bool) (ts : Tokens) : Option Program := do
  let t ← header r ts
  match readAll ⟨r,false⟩ (schedule r) t with
  | some xs => return ⟨⟨r,false⟩,xs⟩
  | none => return ⟨⟨r,true⟩,← readAll ⟨r,true⟩ (schedule r) t⟩

def parse (ts : Tokens) : Option Program := parseAs false ts <|> parseAs true ts
end JsProof.Test262.IntlTemporalZone
