import Test262IntlRelativePhrasesChecks

/-!
Object.entries consumes freshly created non-indexed data keys in
source order. Check uniqueness, exact unit coverage, the optional
exception helper and the end of the for-of loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelativePhrases
open Values Objects


open Intl.Phrase
open PromiseMethod (take)
namespace Read

def loop (mode : Table) (array auto : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "const"] ts
  if mode = .longEN then
    let t ← take [.word "unit",.word "of",.word "units",.rp,.lc] t
    if auto && !array then return ← defaults t
    return t
  let names := if mode = .shortEN then "unitStrings" else "expected"
  let t ← take [.lb,.word "unitArgument",.comma,.word names,.rb,.word "of",.word "Object",
    .dot,.word "entries",.lp,.word "units",.rp,.rp,.lc] t
  if mode = .shortEN then
    return ← take [.word "const",.lb,.word "singular",.comma,.word "plural",.eq,.word "singular",
      .rb,.eq,.word "unitStrings",.semi] t
  return t

def trials (k : Table) (array auto : Bool) : Nat → Tokens → Option (List Check)
  | _,[⟨.rc,_⟩] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← check k array auto ts
    return x::(← trials k array auto n t)

def start (t : Tokens) :=
  if let ⟨.word "function",_⟩::⟨.word "verifyFormatParts",_⟩::_ := t then true else false

def bindAuto (array auto : Bool) (pre : Option Exceptions) (rows : List Row)
    (t : Tokens) : Option (List Row × Tokens) := do
  guard (pre.isSome = (array && auto))
  if !auto then return (rows,t)
  let (xs,t) ← match pre with
    | some p => some (p,t)
    | none => exceptions t
  return (← rows.mapM (withPreset xs array),t)

end Read

def parse (ts : Tokens) : Option Program := do
  let array := Read.start ts
  let t ← if array then Read.arrayFunction ts else some ts
  let (pre,t) ← match t with
    | ⟨.word "function",_⟩::⟨.word "expected",_⟩::_ => do
      let (xs,tail) ← Read.autoFunction t
      pure (some xs,tail)
    | _ => some (none,t)
  let ((k,rows),t) ← Read.table array t
  guard (rows.map Row.unit = units)
  let (layout,t) ← Read.configuration array k t
  let auto := decide (layout = .automatic)
  let (rows,t) ← Read.bindAuto array auto pre rows t
  let t ← Read.loop k array auto t
  let checks ← Read.trials k array auto 12 t
  return ⟨layout,array,rows,checks⟩

end JsProof.Test262.IntlRelativePhrases
