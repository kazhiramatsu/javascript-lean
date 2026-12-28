import ObjectTemporalObservedReads

/-!
Executable and relational descriptions of a late RangeError.
No error is inferred from a missing property, an unsupported conversion
or a plan that would interleave the two kinds of validation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Observed
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

structure Late (k : Options.Kind) (f : Family) (b : Bag) (q : Plan)
    (events : List Event) (err : Reason) : Prop where
  plan : schedule k f = some q
  gets : Reads b q.reads events
  invalid : CheckedUntil b (joint f b k) q.checks err

def evaluate (k : Options.Kind) (f : Family) (b : Bag) : Option (Plan × List Event × Reason) := do
  let q ← schedule k f
  let events ← readAll b q.reads
  let reason ← fault b (joint f b k) q.checks
  return (q,events,reason)

variable {k : Options.Kind} {f : Family} {b : Bag} {q : Plan}
  {events : List Event} {err : Reason}

theorem late_iff : evaluate k f b = some (q,events,err) ↔ Late k f b q events err := by
  constructor
  · intro ok
    obtain ⟨_,a,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,r,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,e,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact ⟨a,reads_iff.mp r,first_fault.mp e⟩
  · rintro ⟨p,r,e⟩
    rw [evaluate,p]
    dsimp only [Bind.bind,Option.bind]
    rw [reads_iff.mpr r]
    dsimp only [Option.bind]
    rw [first_fault.mpr e]
    rfl

theorem Late.unique {q' events' err'} (x : Late k f b q events err)
    (y : Late k f b q' events' err') :
    q = q' ∧ events = events' ∧ err = err' := by
  have eq := Option.some.inj ((late_iff.mpr x).symm.trans (late_iff.mpr y))
  exact ⟨congrArg Prod.fst eq,congrArg (fun t => t.2.1) eq,congrArg (fun t => t.2.2) eq⟩

theorem Late.before_validation (h : Late k f b q events err) :
    Options.readOrder k f = some ((events.filterMap access).map Step.get ++
      q.checks.map fun ⟨key,g⟩ => Step.validate key g) ∧
    (events.filterMap access).all (independent b) = true := by
  rw [h.gets.order]
  exact ⟨scheduled h.plan,h.gets.verified⟩

theorem Late.increment_read (h : Late k f b q events err) (mem : Field.roundingIncrement ∈ q.reads) :
    ∃ n x, fetch .roundingIncrement b = some (.natural n) ∧
      Increment.Evaluates (some (Number.ofNat n)) (some x) ∧ 1 ≤ x ∧ x ≤ 1000000000 := by
  obtain ⟨v,hit,ok⟩ := h.gets.observed _ mem
  cases v with
  | absent | text => cases ok
  | natural n =>
    obtain ⟨x,step,range⟩ := increment ok
    exact ⟨n,x,hit,step,range⟩

theorem Late.no_missing (h : Late k f b q events err) (key : Field) (mem : key ∈ q.reads) :
    fetch key b ≠ none := by
  obtain ⟨_,hit,_⟩ := h.gets.observed _ mem
  rw [hit]
  intro bad
  cases bad

end JsProof.Objects.Temporal.Observed
