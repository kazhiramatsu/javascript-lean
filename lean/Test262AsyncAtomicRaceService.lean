import Test262AsyncAtomicRaceRun

/-!
Success requires an effective notification and both jobs in the worker. The parent may make any finite number of polling misses. The first successful attempt determines the relative order of the await reaction and the adoption job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicRace
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicAgent (View)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper notifiedText)
open AsyncAtomicAgent (Ledger message unit Reading Started)
open Async (Outcome)

/-- poll n is the worker clock observed by the nth getReport attempt.
Cofinality is a host progress condition independent of wall-clock time.
The first attempt may see a report, or a retry may read it later. -/
structure Polling where
  poll : Nat → Nat
  ordered : ∀ i, poll i ≤ poll (i+1)

def Repeated (r : Polling) := ∀ t, ∃ n, t ≤ r.poll n

structure First (c : Clock agent) (r : Polling) (n : Nat) : Prop where
  earlier : ∀ i, i < n → (c.phase (r.poll i)).messages = []
  hit : c.phase (r.poll n) = .reported

theorem first_hit {c : Clock agent} {r : Polling} (hit : c.phase (r.poll n) = .reported) :
    ∃ i, i ≤ n ∧ First c r i := by
  have earlier : ∀ j, (∃ i, i < j ∧ First c r i) ∨
      (∀ i, i < j → (c.phase (r.poll i)).messages = []) := by
    intro j
    induction j with
    | zero => exact .inr (fun _ bad => by cases bad)
    | succ j ih =>
      rcases ih with ⟨i,lt,got⟩ | all
      · exact .inl ⟨i,Nat.lt_succ_of_lt lt,got⟩
      · cases eq : c.phase (r.poll j) with
        | reported => exact .inl ⟨_,Nat.lt_succ_self _,all,eq⟩
        | pendingJob | awaiting =>
          right
          intro i le
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ le) with lt | same
          · exact all i lt
          · rw [same,eq]; rfl
  rcases earlier n with ⟨i,lt,got⟩ | all
  · exact ⟨i,Nat.le_of_lt lt,got⟩
  · exact ⟨n,Nat.le_refl _,all,hit⟩

theorem First.unique (a : First c r i) (b : First c r j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | same | gt
  · have empty := b.earlier i lt
    rw [a.hit] at empty
    cases empty
  · exact same
  · have empty := a.earlier j gt
    rw [b.hit] at empty
    cases empty

theorem received (c : Clock agent) (r : Polling) (fair : Serviced c) (again : Repeated r) :
    ∃ i, First c r i := by
  obtain ⟨t,reported⟩ := (completion_iff _).mpr fair
  obtain ⟨n,le⟩ := again t
  have hit : c.phase (r.poll n) = .reported := by
    have enough := final c reported (r.poll n - t)
    rw [Nat.add_sub_of_le le] at enough
    exact enough
  obtain ⟨i,_,first⟩ := first_hit hit
  exact ⟨i,first⟩

structure Success (p : Program) (polls : Nat) (place : Place) (c : Clock 1)
    (r : Polling) (i : Nat) (out : AsyncAtomicAgent.Result) : Prop where
  notice : decideRoute p polls place = some unit
  arrival : First c r i
  actual : (c.phase (r.poll i)).messages = [p.answer]
  reaction : Delivered p.view (decide (i = 0)) out

theorem Runs.observation_iff (ok : Runs strict p n) (polls : Nat) (place : Place)
    (c : Clock 1) (r : Polling) (again : Repeated r) :
    (∃ i out, Success p polls place c r i out) ↔ accepted place ∧ Serviced c := by
  constructor
  · rintro ⟨i,out,attained⟩
    exact ⟨(ok.success_iff polls place).mp attained.notice,
      (completion_iff c).mp ⟨_,attained.arrival.hit⟩⟩
  · rintro ⟨timely,fair⟩
    obtain ⟨i,first⟩ := received c r fair again
    have timelyRun := ok.early polls place timely
    obtain ⟨out,parent⟩ := timelyRun.parent (decide (i = 0))
    exact ⟨i,out,timelyRun.calls,first,by rw [first.hit,ok.answer]; rfl,parent⟩

def immediate : Polling := ⟨fun i => 2+i,fun _ => Nat.le_succ _⟩
def delayed : Polling := ⟨fun i => i,fun _ => Nat.le_succ _⟩

theorem retry : Repeated delayed ∧ First (prompt 1) delayed 2 :=
  ⟨fun t => ⟨t,Nat.le_refl _⟩,fun i lt => by
    cases i with
    | zero => rfl
    | succ i =>
      have zero := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ lt))
      rw [zero]; rfl,rfl⟩

theorem available : Repeated immediate ∧ First (prompt 1) immediate 0 :=
  ⟨fun t => ⟨t,Nat.le_add_left _ _⟩,⟨(fun _ bad => by cases bad),rfl⟩⟩

end JsProof.Test262.AsyncAtomicRace
