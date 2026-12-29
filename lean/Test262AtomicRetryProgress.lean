import Test262AtomicRetryMachine

/-!
Arbitrary finite and infinite retry histories. A positive notification and a registration each consume one unit of work. Zero results can repeat indefinitely if registration is starved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicRetry
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AsyncAtomicPair (Agent)
open AtomicWaitGate (Layout)

variable {p q : Pool}

def Pool.left : Pool → Nat
  | .empty => 4
  | .single _ => 3
  | .pair _ | .sent _ false => 2
  | .sent _ true => 1
  | .done _ => 0

def weight : Command → Nat
  | .miss => 0
  | _ => 1

def progress : List Command → Nat
  | [] => 0
  | c::cs => weight c + progress cs

theorem Move.decreases (ok : Move m p c q) : q.left + weight c = p.left := by
  cases ok with
  | park ok =>
    rename_i x
    cases p with
    | empty | pair | done => cases ok <;> rfl
    | single y => cases x <;> cases y <;> cases ok <;> rfl
    | sent y b => cases b <;> cases x <;> cases y <;> cases ok <;> rfl
  | miss => rfl
  | wake ok =>
    cases p with
    | empty | done => cases ok
    | single y | pair y => cases y <;> cases m <;> cases ok <;> rfl
    | sent y b => cases b <;> cases y <;> cases m <;> cases ok <;> rfl

theorem Steps.accounted (ok : Steps m p cs q) :
    progress cs + q.left = p.left := by
  induction ok with
  | nil => exact Nat.zero_add _
  | cons one _ ih =>
    rw [progress,Nat.add_assoc,ih,Nat.add_comm,one.decreases]

theorem Steps.finished (ok : Steps m .empty cs q) :
    progress cs = 4 ↔ ∃ x, q = .done x := by
  have eqn := ok.accounted
  change progress cs + q.left = 4 at eqn
  constructor
  · intro four
    rw [four] at eqn
    cases q with
    | empty | single | pair => cases eqn
    | sent _ b => cases b <;> cases eqn
    | done x => exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact eqn

theorem Move.live (ok : Move m p c q) : p.live = true := by
  cases ok with
  | miss live => exact live
  | wake ok => exact (grant_live ok).1
  | park ok => cases p <;> first | rfl | cases ok

/-- There is a non-stuttering transition from every live configuration.
No liveness assumption about firmware, scheduling or polling is used. -/
theorem enabled (ok : p.Valid m) (live : p.live = true) :
    ∃ c q, Move m p c q ∧ weight c = 1 := by
  cases p with
  | empty => exact ⟨.park .a,.single .a,.park rfl,rfl⟩
  | single x =>
    exact ⟨.park x.other,.pair x,.park (by cases x <;> rfl),rfl⟩
  | pair x =>
    cases m with
    | shared => exact ⟨.wake x,.sent x true,.wake rfl,rfl⟩
    | split => exact ⟨.wake .b,.sent .b true,.wake rfl,rfl⟩
  | sent x b =>
    cases b with
    | false => exact ⟨.park x.other,.sent x true,.park (by cases x <;> rfl),rfl⟩
    | true =>
      exact ⟨.wake x.other,.done x,.wake (by rw [Pool.grant,ite_eq_left (show m = .shared ∨ x = .b from ok)]),rfl⟩
  | done => cases live

/-- Every finite admissible prefix has a completing extension.
An agent may register at any time between zero results. -/
theorem extend (ok : p.Valid m) : ∃ cs x, Steps m p cs (.done x) := by
  suffices ∀ n r, r.Valid m → r.left = n → ∃ cs x, Steps m r cs (.done x) from
    this _ p ok rfl
  intro n
  induction n with
  | zero =>
    intro r _ h
    cases r with
    | sent _ b => cases b <;> cases h
    | empty | single | pair => cases h
    | done x => exact ⟨[],x,.nil⟩
  | succ n ih =>
    intro r good h
    have live : r.live = true := by cases r <;> first | rfl | cases h
    obtain ⟨c,t,step,one⟩ := enabled good live
    have down := step.decreases
    rw [one,h] at down
    obtain ⟨cs,x,rest⟩ := ih t (step.valid good) (Nat.succ.inj down)
    exact ⟨c::cs,x,.cons step rest⟩

/-- Fair service concerns productive transitions. Host report transport
and agent suspension are projected away here and have their own obligations. -/
def Fair (m : Mode) (s : Nat → Pool) : Prop :=
  ∀ i, (s i).live = true → ∃ j cs, i < j ∧ Steps m (s i) cs (s j) ∧ 0 < progress cs

theorem Fair.finishes (ok : Fair m s) :
    ∀ i, ∃ j x, i ≤ j ∧ s j = .done x := by
  intro i
  suffices ∀ n k, (s k).left ≤ n → ∃ j x, k ≤ j ∧ s j = .done x from
    this _ i (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro k small
    have z := Nat.eq_zero_of_le_zero small
    cases h : s k with
    | done x => exact ⟨k,x,Nat.le_refl k,h⟩
    | sent _ b => rw [h] at z; cases b <;> cases z
    | _ => rw [h] at z; cases z
  | succ n ih =>
    intro k bound
    by_cases ready : (s k).live = true
    · obtain ⟨j,cs,later,path,positive⟩ := ok k ready
      have sum := path.accounted
      rw [← sum] at bound
      have lt := Nat.lt_add_of_pos_left (n := (s j).left) positive
      obtain ⟨last,x,reach,done⟩ := ih j (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt bound))
      exact ⟨last,x,Nat.le_trans (Nat.le_of_lt later) reach,done⟩
    · cases h : s k with
      | done x => exact ⟨k,x,Nat.le_refl _,h⟩
      | _ => rw [h] at ready; exact (ready rfl).elim

end JsProof.Test262.AtomicRetry
