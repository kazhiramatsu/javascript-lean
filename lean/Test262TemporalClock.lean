import Test262TemporalClockRead

/-!
The file is a diagnostic. Its portable assertion is an exact
characterization of success for every legal triple of host readings.
A sufficient host premise and three concrete failures are included.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalClock
open Objects Objects.Temporal Objects.Temporal.Now
open Values (Number Text)
open GeneratorMeta (V key str ascii)

def Report (p : Program) (q : Readings) : Option Text :=
  match outcome q with
  | .pass => none
  | .lowerFailed => some p.lo
  | .upperFailed => some p.hi

theorem reports (p : Program) (q : Readings) :
    Report p q = none ↔ enclosed q.before.ns q.sample.ns q.after.ns := by
  rw [← pass_iff]
  unfold Report
  cases outcome q <;> simp

def Ordered (q : Readings) :=
  q.before.ns ≤ q.sample.ns ∧ q.sample.ns ≤ q.after.ns ∧ 0 ≤ q.sample.ns

theorem truncate_nonnegative (x : Int) (h : 0 ≤ x) : x.tdiv 1000000 = x / 1000000 := by
  cases x with
  | ofNat => rfl
  | negSucc n => exact False.elim (Int.not_lt_of_ge h (Int.negSucc_lt_zero n))

theorem conditional {q : Readings} (ordered : Ordered q) : outcome q = .pass := by
  apply (pass_iff _).mpr
  rw [enclosed,quotient,truncate_nonnegative _ ordered.2.2]
  exact ⟨Int.ediv_le_ediv (by decide) ordered.1,Int.ediv_le_ediv (by decide) ordered.2.1⟩

def zero : Now.Reading := ⟨0,by decide⟩
def tick : Now.Reading := ⟨1000000,by decide⟩
def beforeEpoch : Now.Reading := ⟨-1,by decide⟩

theorem witnesses (p : Program) :
    Report p ⟨zero,tick,tick⟩ = none ∧
    Report p ⟨tick,zero,zero⟩ = some p.lo ∧
    Report p ⟨zero,tick,zero⟩ = some p.hi ∧
    Report p ⟨beforeEpoch,beforeEpoch,beforeEpoch⟩ = some p.hi :=
  ⟨rfl,rfl,rfl,rfl⟩

def Diagnostic (s : Bool) (p : Program) :=
  (∀ (S : Type) (r : TemporalNow.Realm) (m : Methods) (w : World S), Live r m w →
    ∀ q : Readings, ∃ i t, Evaluated s q r m w t i ∧
      BinaryScript.Big.run .div q.sample.ns p.divisor = some (.ok (quotient q.sample.ns)) ∧
      (Report p q = none ↔ enclosed q.before.ns q.sample.ns q.after.ns) ∧
      (Ordered q → outcome q = .pass)) ∧
  Report p ⟨zero,tick,tick⟩ = none ∧
  Report p ⟨tick,zero,zero⟩ = some p.lo ∧
  Report p ⟨zero,tick,zero⟩ = some p.hi ∧
  Report p ⟨beforeEpoch,beforeEpoch,beforeEpoch⟩ = some p.hi

theorem diagnostic {p : Program} (ok : check p = true) (s : Bool) : Diagnostic s p := by
  have factor : p.divisor = 1000000 := of_decide_eq_true ok
  refine ⟨?_,witnesses p⟩
  intro S r m w live q
  obtain ⟨i,t,run⟩ := evaluate live s q
  exact ⟨i,t,run,by rw [factor];rfl,reports p q,conditional⟩

theorem realized {p : Program} {s : Bool} (ok : Diagnostic s p) (q : Readings) :
    ∃ i t, Evaluated s q TemporalNow.Fixture.realm Fixture.methods Fixture.world t i := by
  obtain ⟨i,t,ran,_⟩ := ok.1 _ _ _ _ Fixture.live q
  exact ⟨_,_,ran⟩

def Judgment (s : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll s effective ts ∧ parse ts = some p ∧ Diagnostic s p

theorem bindClock {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Judgment strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,diagnostic ok strict⟩

end JsProof.Test262.TemporalClock
