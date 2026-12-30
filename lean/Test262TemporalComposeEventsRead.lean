import Test262TemporalComposeEventsResult

/-!
Accept the two declaration orders and the explicit clearing of
the log in the UTC cases. The only shorthand binding admitted in the
outer observer is the inner plainTime bag immediately declared above.
Its object-valued result bypasses toPrimitiveObserver.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalComposeEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open TemporalFieldEvents (numeric Converted converted computed Resolved resolved accesses
  Fresh)
open TemporalBagEvents.Read (binding clear compare empty bag array)

namespace Read

def call (name : String) (m : Mode) :=
  take [.word name,.dot,.word m.method.name,.lp]

def finish (k : String) (ts : Tokens) : Option Tokens := do
  compare "expected" (← take [.word k,.rp,.semi] ts)

def plain (seen : Events) (ts : Tokens) : Option Program := do
  let (b,t) ← bag "fields" ts
  let (name,t) ← word (← take [.word "const"] t)
  let m ← match name with
    | "date" => some Mode.combine
    | "pmd" => some .year
    | "pym" => some .day
    | "pdt" => some .replace
    | _ => none
  let (i,t) ← TemporalConstruct.construct (← take [.eq] t)
  let [] ← finish "fields" (← call name m (← take [.semi] t)) | none
  return ⟨name,i,m,b,seen⟩

def utc (i : Input) (seen : Events) (ts : Tokens) : Option Program := do
  let (b,t) ← bag "options" ts
  let t ← call "instance" .zone t
  let [] ← clear (← finish "options" (← take [.str (ascii "UTC"),.comma] t)) | none
  return ⟨"instance",i,.zone,b,seen⟩

def nested (ts : Tokens) : Option (Mode × Tokens) := do
  let t ← binding "item" ts
  let (tz,t) ← string (← take [.word "TemporalHelpers",.dot,.word "propertyBagObserver",.lp,
    .word "actual",.comma,.lc,.word "plainTime",.comma,.word "timeZone",.colon] t)
  let (label,t) ← string (← take [.rc,.comma] t)
  let t ← take [.comma,.lb,.str (ascii "timeZone"),.rb,.rp,.semi] t
  return (.nested ⟨label,[(ascii "plainTime",.reference 9),(ascii "timeZone",.text tz)],
    [ascii "timeZone"]⟩,t)

def clock (i : Input) (seen : Events) (ts : Tokens) : Option Program := do
  let ((m,b,k),t) ← if let some (b,t) := bag "plainTimeLike" ts then
      some ((Mode.replace,b,"plainTimeLike"),t)
    else do
      let (b,t) ← bag "plainTime" ts
      let (m,t) ← nested t
      pure ((m,b,"item"),t)
  let [] ← clear (← finish k (← call "instance" m t)) | none
  return ⟨"instance",i,m,b,seen⟩

end Read

def parse (ts : Tokens) : Option Program := do
  if let some t := empty ts then
    let (seen,t) ← array "expected" t
    let (i,t) ← TemporalBagEvents.Read.instanceDecl t
    return ← Read.clock i seen t
  let (seen,t) ← array "expected" ts
  let t ← empty t
  if let some (i,t) := TemporalBagEvents.Read.instanceDecl t then
    return ← Read.utc i seen t
  Read.plain seen t

end JsProof.Test262.TemporalComposeEvents
