import ObjectTemporalAliasSlots
import Test262TemporalInvalidLex

/-!
Constructor fields are ISO fields for all calendars. Consume the calendar
argument separately and reuse the exact numeric and BigInt constructor
conversion. The argument after the calendar is retained for both
PlainMonthDay and PlainYearMonth.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalAlias
open Objects Objects.Temporal Objects.Temporal.Alias
open Values (Text)
open TemporalConstruct (Literal atIndex exact_args)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll
abbrev Input := TemporalConstruct.Input

def position : Family → Option Nat
  | .date => some 3
  | .dateTime => some 9
  | .monthDay | .yearMonth | .zonedDateTime => some 2
  | _ => none

def source : Option Literal → Option Text
  | none | some .missing => some ISO.isoId
  | some (.text id) => some id
  | _ => none

def fields (q : Input) (n : Nat) : Input := ⟨q.family,q.args.set n .missing⟩

def construct (q : Input) : Option Cell := do
  guard (q.args.all Literal.safe)
  let n ← position q.family
  let raw ← source (atIndex q.args n)
  let id ← Alias.resolve raw
  let v ← (fields q n).evaluate
  let d ← extract v
  return ⟨d,id⟩

structure Constructed (q : Input) (x : Cell) : Prop where
  listed : (TemporalBuiltin.Target.ctor q.family.name).Listed
  exactArgs : ∀ a, a ∈ q.args → a.Exact
  read : ∃ n raw, position q.family = some n ∧ source (atIndex q.args n) = some raw ∧
    Alias.Resolved CalendarId.all raw x.calendar ∧
    TemporalConstruct.Input.Valid (fields q n) x.data.payload
  family : x.family = q.family
  valid : x.valid

theorem ctor {f : Family} {n : Nat} (ok : position f = some n) :
    (TemporalBuiltin.Target.ctor f.name).Listed := by
  apply TemporalBuiltin.listed
  cases f <;> first | cases ok; decide | decide

theorem unpack {a : Option α} {k : α → Option β} {out : β}
    (ok : a.bind k = some out) : ∃ v, a = some v ∧ k v = some out := by
  cases a with
  | none => cases ok
  | some v => exact ⟨v,rfl,ok⟩

theorem constructed {q : Input} {x : Cell} (ok : construct q = some x) :
    Constructed q x := by
  unfold construct at ok
  cases safe : q.args.all Literal.safe with
  | false => rw [safe] at ok; cases ok
  | true =>
    rw [safe] at ok
    simp only [guard,ite_true,Bind.bind,Option.bind,Option.pure_def] at ok
    obtain ⟨n,pos,ok⟩ := unpack ok
    obtain ⟨raw,arg,ok⟩ := unpack ok
    obtain ⟨id,key,ok⟩ := unpack ok
    obtain ⟨v,hit,ok⟩ := unpack ok
    obtain ⟨d,get,ok⟩ := unpack ok
    cases ok
    have converted := TemporalConstruct.valid hit
    rw [← extracted get] at converted
    exact ⟨ctor pos,exact_args safe,⟨n,raw,pos,arg,Alias.resolved key,converted⟩,
      converted.2.2.1,converted.2.2.2⟩

end JsProof.Test262.TemporalAlias
