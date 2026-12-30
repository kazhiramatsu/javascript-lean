import Test262TemporalRelativeRejectRead

/-!
Distinguish the explicit calendar record from a primitive annotated
string. In both array forms the pair description is bound separately
and cannot be substituted for the tested value.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeReject
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.RelativeReject (Form fails Denied dispatch)
open TemporalInvalid (Realm Site Live Row Caught)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Bag)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalLex (Reader word take string arrow)
open TemporalInfinity (mark)

namespace Read

def casesOf (names : Frame) (ts : Tokens) : Option (Action × Source) := do
  let (rows,t) ← pairs 48 (← take [.word "const",.word "invalidStrings",.eq,.lb] ts)
  let (name,t) ← word (← take [.semi,.word "for",.lp,.word "const",.lb] t)
  let t ← take [.comma,.word "description",.rb,.word "of",.word "invalidStrings",.rp,.lc] t
  let (form,t) ← if name = "cal" then do
      let t ← take [.word "const",.word "arg",.eq,.lc,.word "year",.colon,.number 2019,
        .comma,.word "monthCode",.colon,.str (ascii "M11"),.comma,.word "day",.colon,.number 1,
        .comma,.word "calendar",.colon,.word "cal",.rc,.semi] t
      pure (Form.calendar,t)
    else do
      guard (name = "arg")
      pure (Form.string,t)
  let (a,t) ← assertion names "arg" form true t
  let [] ← take [.rc] t | none
  return (a,.pairs true rows)

def casesEach (names : Frame) (ts : Tokens) : Option (Action × Source) := do
  let (rows,t) ← pairs 48 (← take [.lb] ts)
  let t ← take [.dot,.word "forEach",.lp,.lp,.lb,.word "relativeTo",.comma,
    .word "description",.rb,.rp] t
  let (a,t) ← assertion names "relativeTo" .string true (← take [.lc] (← arrow t))
  let [] ← take [.rc,.rp,.semi] t | none
  return (a,.pairs false rows)

def one (names : Frame) (ts : Tokens) : Option (Action × Source) := do
  let (kind,t) ← word ts
  guard (kind = "let" ∨ kind = "const")
  let (name,t) ← word t
  guard (name = "relativeTo" ∨ name = "bad")
  let (s,t) ← string (← take [.eq] t)
  let (a,[]) ← assertion names name .string false (← take [.semi] t) | none
  return (a,.single s)

end Read

def parse (ts : Tokens) : Option Program := do
  let ((n,x),t) ← Read.declaration ts
  let second := Read.declaration t
  let names : Read.Frame := ⟨n,second.map (fun y => y.1.1)⟩
  guard (names.second ≠ some n)
  let t := (second.map Prod.snd).getD t
  let (a,src) ← Read.casesOf names t <|> Read.casesEach names t <|> Read.one names t
  return ⟨x,second.map (fun y => y.1.2),a,src⟩

end JsProof.Test262.TemporalRelativeReject
