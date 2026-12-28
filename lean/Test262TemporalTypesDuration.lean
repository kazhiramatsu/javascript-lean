import Test262TemporalTypesTrace

/-!
Convert a nonempty duration-like literal. Every component defaults to
zero when absent. Creation and negation require a valid duration. Both
materialize fresh objects before the options argument is checked.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalTypes
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

def component (xs : Bag) (k : Part) : Int :=
  match lookup k xs with
  | some (.int z) => z
  | _ => 0

def duration (xs : Bag) : Duration where
  days := component xs .days
  hours := component xs .hours
  microseconds := component xs .microseconds
  milliseconds := component xs .milliseconds
  minutes := component xs .minutes
  months := component xs .months
  nanoseconds := component xs .nanoseconds
  seconds := component xs .seconds
  weeks := component xs .weeks
  years := component xs .years

def negateDuration (d : Duration) : Duration where
  days := -d.days
  hours := -d.hours
  microseconds := -d.microseconds
  milliseconds := -d.milliseconds
  minutes := -d.minutes
  months := -d.months
  nanoseconds := -d.nanoseconds
  seconds := -d.seconds
  weeks := -d.weeks
  years := -d.years

theorem double_negation (d : Duration) : negateDuration (negateDuration d) = d := by
  cases d
  simp only [negateDuration,Int.neg_neg]

def validDuration (xs : Bag) (sub : Bool) :=
  !xs.isEmpty && admissible durationKeys xs && decide (scan xs durationKeys = some .proceed) &&
  (duration xs).valid && (!sub || (negateDuration (duration xs)).valid)

variable {S : Type} {w t : World S} {r : Realm} {s : Site} {e : TypeErrorInfo} {i : ObjectId} {xs : Bag} {sub : Bool}

structure CreatedDuration (r : Realm) (w : World S) (d : Duration)
    (i : ObjectId) (t : World S) : Prop where
  created : w.create r.prototype (.duration d) = some (i,t)
  state : w.Created r.prototype (.duration d) i t

theorem createDuration (r : Realm) (w : World S) {d : Duration} (ok : d.valid = true) :
    ∃ j t, CreatedDuration r w d j t ∧ w.extendsHeap t := by
  obtain ⟨_,_,run,state⟩ := World.created w r.prototype (v := .duration d) ok
  exact ⟨_,_,⟨run,state⟩,state.2.2.2.2.2.2⟩

def ToDuration (r : Realm) (w : World S) (xs : Bag) (i : ObjectId) (sub : Bool)
    (t : World S) :=
  w.internal i = none ∧ xs ≠ [] ∧ Access w i xs durationKeys .proceed ∧
  ∃ j u, CreatedDuration r w (duration xs) j u ∧
    if sub then ∃ k, CreatedDuration r u (negateDuration (duration xs)) k t else t = u

theorem toDuration (h : Stored r xs i w) (clean : Clean r w) (ok : validDuration xs sub = true) :
    ∃ t, ToDuration r w xs i sub t ∧ w.extendsHeap t := by
  rw [validDuration,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  have ne : xs ≠ [] := by
    intro empty
    have yes := ok.1.1.1.1
    rw [empty] at yes
    cases yes
  have reads := access h clean (ks := durationKeys) (stage := .proceed) (of_decide_eq_true ok.1.1.2)
  obtain ⟨j,u,d,wu⟩ := createDuration r w ok.1.2
  cases sub with
  | false => exact ⟨_,⟨h.2,ne,reads,j,u,d,rfl⟩,wu⟩
  | true =>
    have valid : (negateDuration (duration xs)).valid = true := ok.2
    obtain ⟨k,t,f,ut⟩ := createDuration r u valid
    exact ⟨t,⟨h.2,ne,reads,j,u,d,k,f⟩,World.append wu ut⟩

end JsProof.Test262.TemporalTypes
