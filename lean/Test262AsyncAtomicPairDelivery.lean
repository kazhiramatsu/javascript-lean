import Test262AsyncAtomicPairOrder

/-!
Each owning agent has its own clock and reaction queue. A common scheduler can delay either worker. The report channel preserves the first publication, with either winner permitted on a common time boundary. The second polling loop starts after the first read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicPair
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
open AsyncAtomicAgent (Ledger message unit)
open Async (Outcome)
open AsyncAtomicRace (Clock Serviced Polling Repeated First applySchedule clear pending sent notify Cut)

open AsyncAtomicRace (completion_iff delayed)
abbrev Clocks := (x : Agent) → Clock x.id

def Fair (cs : Clocks) := ∀ x, Serviced (cs x)

def Leads (cs : Clocks) (x : Agent) : Prop :=
  ∀ t, (cs x.other).phase t = .reported → (cs x).phase t = .reported

theorem leads {cs : Clocks} {x : Agent} (a : First (cs x) delayed i) (b : First (cs x.other) delayed j)
    (order : i ≤ j) : Leads cs x := by
  intro t done
  have after : j ≤ t := by
    rcases Nat.lt_or_ge t j with earlier | enough
    · have no := b.earlier t earlier
      change ((cs x.other).phase t).messages = [] at no
      rw [done] at no
      cases no
    · exact enough
  have atI : (cs x).phase i = .reported := a.hit
  have le := Nat.le_trans order after
  have eq := AsyncAtomicRace.final _ atI (t-i)
  rw [Nat.add_sub_of_le le] at eq
  exact eq

theorem leader (fair : Fair cs) : ∃ x, Leads cs x := by
  obtain ⟨i,first⟩ := AsyncAtomicRace.received (cs .a) delayed (fair _) AsyncAtomicRace.retry.1
  obtain ⟨j,second⟩ := AsyncAtomicRace.received (cs .b) delayed (fair _) AsyncAtomicRace.retry.1
  rcases Nat.le_total i j with le | le
  · exact ⟨.a,leads first second le⟩
  · exact ⟨.b,leads second first le⟩

def next (r : Polling) (n : Nat) : Polling where
  poll := fun i => r.poll (n+1+i)
  ordered := fun i => r.ordered (n+1+i)

theorem nondecreasing (r : Polling) (k d : Nat) : r.poll k ≤ r.poll (k+d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans ih (r.ordered (k+d))

theorem repeated (again : Repeated r) (n : Nat) : Repeated (next r n) := by
  intro t
  obtain ⟨i,bound⟩ := again t
  refine ⟨i,Nat.le_trans bound ?_⟩
  change r.poll i ≤ r.poll (n+1+i)
  rw [Nat.add_comm]
  exact nondecreasing ..

structure Arrival (cs : Clocks) (r : Polling) (x : Agent) (n k : Nat) : Prop where
  order : Leads cs x
  first : First (cs x) r n
  second : First (cs x.other) (next r n) k

theorem arrived (fair : Fair cs) (again : Repeated r) (order : Leads cs x) :
    ∃ n k, Arrival cs r x n k := by
  obtain ⟨n,first⟩ := AsyncAtomicRace.received _ _ (fair x) again
  obtain ⟨k,second⟩ := AsyncAtomicRace.received _ _ (fair x.other) (repeated again n)
  exact ⟨n,k,order,first,second⟩

theorem Arrival.served (received : Arrival cs r x n k) : Fair cs := by
  have fst : Serviced (cs x) := (completion_iff _).mp ⟨_,received.first.hit⟩
  have snd : Serviced (cs x.other) := (completion_iff _).mp ⟨_,received.second.hit⟩
  intro y
  cases x <;> cases y
  · exact fst
  · exact snd
  · exact snd
  · exact fst

theorem Arrival.silent (received : Arrival cs r x n k) (i : Nat) (early : i < n) :
    ((cs x).phase (r.poll i)).messages = [] ∧
    ((cs x.other).phase (r.poll i)).messages = [] := by
  have missed := received.first.earlier i early
  refine ⟨missed,?_⟩
  cases eq : (cs x.other).phase (r.poll i) with
  | pendingJob | awaiting => rfl
  | reported =>
    rw [received.order _ eq] at missed
    cases missed

theorem Arrival.unique (a : Arrival cs r x n k) (b : Arrival cs r x i j) :
    n = i ∧ k = j := by
  have same := a.first.unique b.first
  cases same
  exact ⟨rfl,a.second.unique b.second⟩

end JsProof.Test262.AsyncAtomicPair
