import Test262TemporalRejectStrings

/-!
The helper tables are an explicit part of the trusted harness projection.
A second realm checks every string and its position against the pinned
helper. The source parser preserves which helper ran and when the fixture
was allocated. The factory exercises both overflow modes.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRejectHelper
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Fixture Row Attempt Live Ready Caught Shared Loaded)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word arrow family string)
open TemporalRejectStrings (Bound)
open TemporalInvalid (Unpack)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalRejectStrings.lexAll

def yearMonthData : List String := ["2020-13","1976-11[u-ca=gregory]","1976-11[u-ca=hebrew]","1976-11[U-CA=iso8601]","1976-11[u-CA=iso8601]","1976-11[FOO=bar]","+999999-01","-999999-01","1976-11[?]","1976-11[Bad/IANA/00]"]

def monthDayData : List String := ["11-18junk","11-18[u-ca=gregory]","11-18[u-ca=hebrew]","11-18[U-CA=iso8601]","11-18[u-CA=iso8601]","11-18[FOO=bar]","-999999-01-01[u-ca=gregory]","-999999-01-01[u-ca=chinese]","+999999-01-01[u-ca=gregory]","+999999-01-01[u-ca=chinese]","11-18[?]","11-18[Bad/IANA/00]"]

def elements (md : Bool) : List Row :=
  (if md then monthDayData else yearMonthData).map fun s => .single (ascii s)

def yearSite : Site := ⟨.yearMonth,.fromString⟩

inductive Program where
  | ordinary (md : Bool) (p : TemporalRejectStrings.Program)
  | factory
  deriving Repr, Lean.ToExpr

def helper (md : Bool) (ts : Tokens) :=
  let helperName := if md then "plainMonthDayStringsInvalid" else "plainYearMonthStringsInvalid"
  take [.word "TemporalHelpers",.dot,.word "ISO",.dot,.word helperName,.lp,.rp,.rp,.lc] ts

def assertion (mode : String) (ts : Tokens) : Option Tokens := do
  let t ← TemporalRejectStrings.beginCall ts
  take [.word "Temporal",.dot,.word "PlainYearMonth",.dot,.word "from",.lp,.word "input",.comma,
    .lc,.word "overflow",.colon,.str (ascii mode),.rc,.rp,.rp,.semi] t

def parse (ts : Tokens) : Option Program := do
  if let some t := take [.word "for",.lp,.word "const",.word "input",.word "of"] ts then
    let t ← assertion "reject" (← helper false t)
    let [] ← take [.rc] (← assertion "constrain" t) | none
    return .factory
  let (name,t) ← word (← take [.word "const"] ts)
  guard (name = "arg2" ∨ name = "instance")
  let (v,t) ← TemporalConstruct.construct (← take [.eq] t)
  guard (v.family = .yearMonth ∨ v.family = .monthDay)
  let md := decide (v.family = .monthDay)
  let b : Option Fixture := some ⟨name,v⟩
  let t ← helper md (← take [.semi,.word "for",.lp,.word "const",.word "arg",.word "of"] t)
  let (s,a,t) ← TemporalInvalid.Read.site b (← TemporalRejectStrings.beginCall t)
  let t ← TemporalRejectStrings.label false t
  let (calls,t) ← match a with
    | .compare _ _ => do
      let (f,t) ← family (← TemporalRejectStrings.beginCall t)
      guard (f = s.family)
      let (next,t) ← TemporalInvalid.Read.compare b (← take [.dot,.word "compare",.lp] t)
      pure ([a,next],← TemporalRejectStrings.label false t)
    | .receiver => some ([a],t)
    | _ => none
  let [] ← take [.rc] t | none
  return .ordinary md ⟨⟨s,b,true,false,elements md,calls⟩,false⟩

inductive Phase where
  | syntax
  | bounds
  deriving Repr, DecidableEq

/-- Limit the later failure to an ISO short form. No host can fail
calendar resolution between parsing it and reading overflow. -/
def phase (x : Text) : Option Phase :=
  match RejectStrings.shape .yearMonth x with
  | none => some .syntax
  | some (c,a) =>
    if c.shortForm then
      if (a.calendar.getD ISO.isoId).map ISO.lowerASCII != ISO.isoId then some .syntax
      else if !RejectStrings.within .yearMonth c.parts a then some .bounds
      else none
    else none

def factoryRow : Row → Bool
  | .single x => (phase x).isSome
  | _ => false

def check : Program → Bool
  | .ordinary _ p => TemporalRejectStrings.check p
  | .factory => yearSite.target.admitted && (elements false).all factoryRow

end JsProof.Test262.TemporalRejectHelper
