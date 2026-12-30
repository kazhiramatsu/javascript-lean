import Test262TemporalInlineOptionsSyntax

/-!
Preserve the callee, argument order, arrow line-terminator restriction,
helper kind and assertion values. The optional extra string in a SameValue
assertion is a literal argument with no effect on the comparison.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInlineOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live Fixture)
open TemporalTypes (Part Atom Stored Clean Bag)
open TemporalDefault (Expect Slot Amount)
open Constrain (Form)
open GeneratorMeta (ascii)
open TemporalLex (Reader take word arrow family endTest)
open TemporalHelpers (Helper)
open TemporalText.Read (expected many)

def openTest (ts : Tokens) : Option (Option Helper × Tokens) := do
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp] ts then return (none,t)
  let (name,t) ← word (← take [.word "TemporalHelpers",.dot] ts)
  let methods : List Helper := [.date,.dateTime,.time,.yearMonth,.monthDay]
  let h ← methods.find? (fun x => x.name == name)
  return (some h,← take [.lp] t)

def closeTest (kind : Option Helper) (ts : Tokens) : Option (Expected × Tokens) := do
  if let some h := kind then
    let (xs,t) ← many h.arity ts
    return (.date (.helper h xs),← endTest t)
  if let some t := take [.dot,.word "epochNanoseconds",.comma] ts then
    let (.big n,t) ← expected t | none
    let t := (take [.comma,.str (ascii "UTC")] t).getD t
    return (.date (.same "epochNanoseconds" (.big n)),← endTest t)
  let (.integer n,t) ← expected (← take [.comma] ts) | none
  return (.integer n,← endTest t)

def settings (ts : Tokens) : Option (Form × Tokens) := do
  if let some t := take [.lc,.rc,.rp] ts then return (.empty,t)
  let t ← arrow (← take [.lp,.rp] ts)
  return (.arrow,← take [.lc,.rc,.rp] t)

def operands (s : Subject) (ts : Tokens) : Option (Arguments × Tokens) := do
  match s with
  | .member _ .toZonedDateTime =>
    return (.utc,← take [.str (ascii "UTC"),.comma] ts)
  | .compare =>
    let (a,t) ← TemporalTypes.Read.literal ts
    let (b,t) ← TemporalTypes.Read.literal (← take [.comma] t)
    return (.durations a b,← take [.comma] t)
  | _ =>
    let (a,t) ← TemporalTypes.Read.literal ts
    return (.literal a,← take [.comma] t)

def call (s : Subject) (ts : Tokens) : Option (Arguments × Form × Tokens) := do
  let t ← if s.site.op.proto then take [.word "instance"] ts
    else take [.word "Temporal",.dot,.word s.site.family.name] ts
  let (a,t) ← operands s (← take [.dot,.word s.site.op.name,.lp] t)
  let (form,t) ← settings t
  return (a,form,t)

end JsProof.Test262.TemporalInlineOptions
