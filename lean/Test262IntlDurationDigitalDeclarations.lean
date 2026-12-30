import Test262IntlDurationDigitalLex

/-!
Only immutable ordinary literals, a fixed locale and a fixed base style precede formatter allocation. Every named reference resolves in this table. Disjoint identifier classes exclude accidental capture of built-ins.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationDigital
open Values Objects


open Intl.Options (ascii)
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)
abbrev Table (α : Type) := List (String × α)

def lookup (xs : Table α) (name : String) :=
  (xs.find? (fun entry => decide (entry.1 = name))).map Prod.snd

namespace Read

def starts (s key : String) := (IntlDurationPower.consume (bytes key) (bytes s)).isSome

def argument : Reader Fields
  | ⟨.lc,_⟩::ts => do
    let (xs,t) ← IntlDurationPattern.Read.fields 10 ts
    guard (!xs.isEmpty)
    return (xs,t)
  | _ => none

def constants : Nat → Reader (Table Fields)
  | n+1,ts => do
    let ⟨.word "const",_⟩::⟨.word name,_⟩::⟨.eq,_⟩::⟨.lc,b⟩::t := ts
      | some ([],ts)
    guard (starts name "duration" && name != "durations")
    let (xs,t) ← argument (⟨.lc,b⟩::t)
    let t ← take [.semi] t
    let (more,t) ← constants n t
    guard ((lookup more name).isNone)
    return ((name,xs)::more,t)
  | 0,ts => some ([],ts)

def style : List Lexeme := [.word "const",.word "style",.eq,.str (ascii "digital"),.semi]
def locale : List Lexeme := [.word "const",.word "locale",.eq,.str (ascii "en"),.semi]

def digitOption : Reader Config
  | ⟨.word "undefined",_⟩::t => some (.unspecified,t)
  | ⟨.number n,_⟩::t => if n ≤ 9 then some (.digits n,t) else none
  | _ => none

def options (alias : Bool) (t : Tokens) : Option (Config × Tokens) := do
  let t ← take [.word "style"] t
  if alias then
    let t ← take [.comma,.word "fractionalDigits",.colon] t
    digitOption t
  else
    let t ← take [.colon,.str (ascii "digital")] t
    match t with
    | ⟨.rc,_⟩::_ => return (.digital,t)
    | _ =>
      let t ← take [.comma,.word "hoursDisplay",.colon,.str (ascii "auto"),.comma] t
      return (.autoHours,t)

def instances (namedLocale namedStyle : Bool) : Nat → Reader (Table Config)
  | n+1,ts => do
    let ⟨.word bind,_⟩::⟨.word name,_⟩::⟨.eq,_⟩::⟨.word "new",_⟩::t := ts
      | some ([],ts)
    guard (starts name "df" && (bind == "const" || bind == "let"))
    let t ← take [.word "Intl",.dot,.word "DurationFormat",.lp,
      if namedLocale then .word "locale" else .str (ascii "en"),.comma,.lc] t
    let (cfg,t) ← options namedStyle t
    let t ← take [.rc,.rp,.semi] t
    let (more,t) ← instances namedLocale namedStyle n t
    guard ((lookup more name).isNone)
    return ((name,cfg)::more,t)
  | 0,ts => some ([],ts)

end Read
end JsProof.Test262.IntlDurationDigital
