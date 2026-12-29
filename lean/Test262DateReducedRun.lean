import ObjectDateReduced
import Test262DateCalendarReads
import Test262DateRelativeClock
import Test262DateFields
import Test262Assert

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DateReduced
open Objects Objects.Dates
open Values (Text)
open GeneratorMeta (key)
open DateHintRealm (fn)

def offsetRealm := {DateDisplayRealm.realm with
  fn := 25, calls := fun i => DateDisplayRealm.realm.calls i || i == 25}
def proto := DateJSONRealm.put DateDisplayRealm.proto "getTimezoneOffset" 25

def localStart : World Unit :=
  let w := DateDisplayRealm.initial.push fn none
  {w with heap := w.heap.setNode 1 proto}

theorem offsetReady : DateRealm.Live offsetRealm .offset localStart :=
  ⟨⟨DateDisplayRealm.owner,rfl,rfl⟩,⟨proto,rfl,rfl⟩,⟨fn,rfl,rfl,rfl⟩,
    ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl,rfl,rfl,
    ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩

def OffsetRun (w : World Unit) (i : ObjectId) : Prop :=
  TimeClip.Clips (.ofNat 0) (.finite 0) ∧
  DateRealm.Created offsetRealm localStart (.finite 0) i w ∧
  DateRealm.Resolved offsetRealm .offset w i ∧
  enter w (.object i) [] (getter .offset) = some (.normal (.finite 0),w) ∧
  DateExpr.Evaluated [] DateRelative.multiply 0 ∧
  IntrinsicOwn.Reads w.heap 0 (key "parse") (.object 23) ∧ offsetRealm.calls 23 = true

theorem adjusted : ∃ w i, OffsetRun w i := by
  obtain ⟨_,_,made⟩ := DateRealm.create offsetReady (e := .finite 0) (by exact ⟨by decide,by decide⟩)
  have property : TemporalBuiltin.ValueSlot localStart.heap 0 "parse" 23 :=
    ⟨DateDisplayRealm.owner,rfl,rfl⟩
  exact ⟨_,_,TimeClip.run_iff.mp TimeClip.zero.2,made,DateRealm.resolved
    (offsetReady.preserved made.extendsOld) made.holds,(same_heap made.holds.slot rfl).1,
    DateRelative.scaled,IntrinsicOwn.HasSlot.read (DateRealm.keeps made.extendsOld property),rfl⟩

inductive Program where
  | year (src expected : Text)
  | clock (localText dateOnly : Text) (expected : DateFields.Term)
  deriving Lean.ToExpr

def check : Program → Bool
  | .year s t => (Reduced.parse .year s).any fun e => decide (ISO.render e = some (.normal t))
  | .clock s d x =>
    decide (Reduced.parse .localClock s = some (.finite 0)) &&
    (Reduced.parse .day d).any fun e => (DateFields.number x).any (Canonical.number e).sameValue

def Verified : Program → Prop
  | .year s t => ∃ e i w, Reduced.Parsed .year s e ∧
      TimeClip.Clips (Canonical.number e) e ∧
      DateRealm.Created DateDisplayRealm.realm DateDisplayRealm.initial e i w ∧
      DateDisplayRealm.ISORead w i t ∧ Harness.strict (.text t) (.text t) = true
  | .clock s d x => ∃ w i e n, OffsetRun w i ∧ Reduced.Parsed .localClock s (.finite 0) ∧
      Reduced.Parsed .day d e ∧ DateFields.Numbered x n ∧
      (Canonical.number (.finite 0)).sameValue (.ofInt 0) = true ∧
      (Canonical.number e).sameValue n = true

theorem verified {p} (ok : check p = true) : Verified p := by
  cases p with
  | year s t =>
    rw [check] at ok
    cases got : Reduced.parse .year s with
    | none => rw [got] at ok; cases ok
    | some e =>
      rw [got] at ok
      have short := Reduced.parsed got
      have filled : Canonical.Parsed (Reduced.extend .year s) e := by
        cases short with | year _ rule => exact rule
      obtain ⟨_,_,made⟩ := DateRealm.create DateDisplayRealm.ready.base filled.valid
      exact ⟨e,_,_,short,filled.clipped,made,
        (DateDisplayRealm.ready.keep made.extendsOld).isoRead made.holds (of_decide_eq_true ok),
        decide_eq_true rfl⟩
  | clock s d x =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨localText,ok⟩ := ok
    cases day : Reduced.parse .day d with
    | none => rw [day] at ok; cases ok
    | some e =>
      rw [day] at ok
      change (DateFields.number x).any (Canonical.number e).sameValue = true at ok
      cases expected : DateFields.number x with
      | none => rw [expected] at ok; cases ok
      | some n =>
        rw [expected] at ok
        obtain ⟨_,_,ran⟩ := adjusted
        exact ⟨_,_,_,_,ran,Reduced.parsed localText,Reduced.parsed day,DateFields.numbered expected,rfl,ok⟩

end JsProof.Test262.DateReduced
