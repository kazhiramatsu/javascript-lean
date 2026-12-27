import Test262AsyncForbiddenTrace

/-!
Match the separately observed body and continuation checks. The
unextended helper executes only the counter assertion. The legacy branch
also compares identity and may check a newly installed descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncForbidden
open Classes.Restricted (Own RestrictedKey Answer Indirect Change)

/-- A projection of harness calls on a successful execution. A comparison
    and an identity check are distinct events even when they use the same
    ordinary caller value. -/
inductive Check where
  | ownProperty (key : RestrictedKey) (present expected : Bool)
  | numeric (value : Answer) (expected : Nat)
  | different (value : Answer)
  | counter (value expected : Nat)
  deriving Repr, DecidableEq

def Check.passed : Check → Bool
  | .ownProperty _ a b => decide (a = b)
  | .numeric x n => decide (x = .number n)
  | .different x => decide (x ≠ .active)
  | .counter x n => compare x n

def Observation.events : Observation → List Check
  | .direct k a b => [.ownProperty k a b]
  | .indirect r n =>
    (if r.compare then [.numeric r.value n] else []) ++
    (if r.distinguish then [.different r.value] else [])

def Program.events (p : Program) (h : Own) : List Check :=
  (p.observation h).events ++ [.counter (p.after h).count p.final]

theorem Observation.checked (o : Observation) (ok : o.good) :
    o.events.all Check.passed = true := by
  cases o with
  | direct k found expected =>
    change found = expected at ok
    subst found
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,rfl⟩
  | indirect r expected =>
    change r.Passed expected at ok
    unfold events
    rw [List.all_append,Bool.and_eq_true]
    constructor
    · cases cmp : r.compare with
      | false => rfl
      | true => exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (ok.1 cmp),rfl⟩
    · cases diff : r.distinguish with
      | false => rfl
      | true => exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (ok.2 diff),rfl⟩

theorem Finished.all_passed {p : Program} {h : Own} (w : Finished p h) :
    (p.events h).all Check.passed = true := by
  rw [Program.events,List.all_append,Bool.and_eq_true,w.committed]
  have success : compare p.final p.final = true :=
    (comparison_iff w.checked.safe.expected w.checked.safe.expected).mpr rfl
  exact ⟨Observation.checked _ w.checked.body,Bool.and_eq_true_iff.mpr ⟨success,rfl⟩⟩

theorem direct_events {p : Program} {h : Own} {key expected} (w : Finished p h)
    (test : p.probe = .direct key expected) :
    p.events h = [.ownProperty key false false,.counter p.final p.final] := by
  have truth := w.checked.body
  rw [Program.observation,test,observe,Observation.good,absent] at truth
  rw [Program.events,Program.observation,test,observe,Observation.events,absent,← truth,w.committed]
  rfl

theorem absent_events {p : Program} {b} (w : Finished p .absent)
    (test : p.probe = .indirect b) : p.events .absent = [.counter p.final p.final] := by
  rw [Program.events,Program.observation,test,observe,b.standard,Observation.events,w.committed]
  rfl

theorem retained_events {p : Program} {h : Own} {b : Indirect}
    (w : Finished p h) (test : p.probe = .indirect b)
    (skip : (h.configurable && b.enabled) = false)
    (unchecked : (h.configurable && b.verify) = false)
    (seen : h.query ≠ .sentinel) :
    p.events h = [.different h.query,.counter p.final p.final] := by
  rw [Program.events,Program.observation,test,observe,Observation.events,
    Indirect.execute,Indirect.updated,skip,unchecked,ite_eq_right (by decide : ¬false = true),
    w.committed]
  change (if decide (h.query ≠ .sentinel) then [Check.different h.query] else []) ++
    [.counter p.final p.final] = _
  rw [decide_eq_true seen]
  rfl

theorem edited_events {p : Program} {h : Own} {b : Indirect} {n : Nat}
    (w : Finished p h) (test : p.probe = .indirect b)
    (configured : h.configurable = true) (enabled : b.enabled = true)
    (verify : b.verify = true) (write : b.change.assigned = some n) :
    p.events h = [.numeric (.number n) n,.different (.number n),.counter p.final p.final] := by
  have value : (b.execute h).value = .number n := by
    change (b.updated h).query = _
    rw [Indirect.updated,configured,enabled,Bool.true_and,ite_eq_left rfl]
    exact Own.written write h
  have eq : (b.execute h).compare = true := by
    change (h.configurable && b.verify) = true
    rw [configured,verify];rfl
  have diff : (b.execute h).distinguish = true := by
    change decide ((b.execute h).value ≠ .sentinel) = true
    rw [value]
    exact decide_eq_true (by intro h;cases h)
  have checks := w.checked.body
  rw [Program.observation,test,observe,Observation.good] at checks
  have same := Answer.number.inj (value.symm.trans (checks.1 eq))
  rw [Program.events,Program.observation,test,observe,Observation.events,eq,diff,value,same,w.committed]
  rfl

end JsProof.Test262.AsyncForbidden
