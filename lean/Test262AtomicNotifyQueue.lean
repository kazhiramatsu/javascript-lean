import Test262AtomicWaitGate
import ObjectArraySearchWindow

/-!
ECMA-262 (2025) §§25.4.3.10, 25.4.3.12 and 25.4.15. A list is selected by
location. Wakeup and resolution requests are recorded in order. Their host
scheduling and completion are outside the critical-section transition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicNotify
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open Objects.ArraySearch (truncate)

inductive Count where
  | finite (n : Nat)
  | unlimited
  deriving Lean.ToExpr, DecidableEq, Repr

def normalize (n : Number) : Count :=
  match truncate n with
  | .posInfinity => .unlimited
  | .natural k => .finite k
  | .negInfinity | .negative _ => .finite 0

theorem normalized :
    normalize .nan = .finite 0 ∧ normalize .posInfinity = .unlimited ∧
    normalize .negInfinity = .finite 0 ∧ normalize .negZero = .finite 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem positive (small : n ≤ 2^53) : normalize (.ofNat n) = .finite n := by
  rw [normalize,Objects.ArraySearch.trunc_nat small]

theorem negative (small : n+1 ≤ 2^53) : normalize (.ofInt (.negSucc n)) = .finite 0 := by
  rw [normalize,Objects.ArraySearch.trunc_negative small]

inductive Waiter where
  | blocking (agent : Nat)
  | pending (agent capability : Nat) (result : Text)
  deriving Lean.ToExpr, DecidableEq, Repr

inductive Effect where
  | wake (agent : Nat)
  | resolve (capability : Nat) (result : Text)
  | send (agent capability : Nat) (result : Text)
  deriving Lean.ToExpr, DecidableEq, Repr

def dispatch (caller : Nat) : Waiter → Effect
  | .blocking agent => .wake agent
  | .pending agent id value =>
    if caller = agent then .resolve id value else .send agent id value

def Count.used (n : Nat) : Count → Nat
  | .finite k => min k n
  | .unlimited => n

theorem Count.le (n : Nat) (c : Count) : c.used n ≤ n := by
  cases c with
  | finite k => exact Nat.min_le_right k n
  | unlimited => exact Nat.le_refl _

structure Selection where
  removed : List Waiter
  kept : List Waiter
  deriving Repr

def select (count : Count) (old : List Waiter) : Selection :=
  let n := count.used old.length
  ⟨old.take n,old.drop n⟩

def Selected (c : Count) (old : List Waiter) (s : Selection) :=
  s.removed ++ s.kept = old ∧ s.removed.length = c.used old.length

theorem selected (c : Count) (old : List Waiter) : Selected c old (select c old) := by
  refine ⟨List.take_append_drop _ _,?_⟩
  change (old.take (c.used old.length)).length = _
  rw [List.length_take,Nat.min_eq_left (c.le _)]

theorem select_iff : select c old = s ↔ Selected c old s := by
  constructor
  · rintro rfl
    exact selected _ _
  · cases s with
    | mk done tail =>
      rintro ⟨rfl,size⟩
      change done.length = c.used (done ++ tail).length at size
      rw [select,← size]
      dsimp only
      rw [List.take_left,List.drop_left]

theorem Selected.unique (x : Selected c old s) (y : Selected c old t) : s = t :=
  (select_iff.mpr x).symm.trans (select_iff.mpr y)

theorem unlimited (old : List Waiter) : select .unlimited old = ⟨old,[]⟩ :=
  select_iff.mpr ⟨List.append_nil _,rfl⟩

theorem zero (old : List Waiter) : select (.finite 0) old = ⟨[],old⟩ :=
  select_iff.mpr ⟨rfl,by rw [Count.used,Nat.min_eq_left (Nat.zero_le _)]; rfl⟩

theorem empty (c : Count) : select c [] = ⟨[],[]⟩ :=
  select_iff.mpr ⟨rfl,(Nat.eq_zero_of_le_zero (c.le 0)).symm⟩

/-- One transition under the critical section for a specific block and
byte offset. The key identifies the complete location. -/
structure State (S : Type) where
  extra : S
  waiting : Nat → List Waiter
  events : List Effect

def notify (caller key : Nat) (c : Count) (s : State S) : Nat × State S :=
  let chosen := select c (s.waiting key)
  (chosen.removed.length,
    { extra := s.extra
      waiting := fun k => if k = key then chosen.kept else s.waiting k
      events := s.events ++ chosen.removed.map (dispatch caller) })

theorem notified (caller key : Nat) (c : Count) (s : State S) :
    let (n,t) := notify caller key c s
    ∃ sent, sent ++ t.waiting key = s.waiting key ∧ sent.length = n ∧
      n = c.used (s.waiting key).length ∧
      t.events = s.events ++ sent.map (dispatch caller) ∧
      t.extra = s.extra ∧ ∀ k, k ≠ key → t.waiting k = s.waiting k := by
  have split := selected c (s.waiting key)
  refine ⟨(select c (s.waiting key)).removed,?_,rfl,split.2,rfl,rfl,?_⟩
  · dsimp only [notify]
    rw [ite_eq_left rfl]
    exact split.1
  · intro k ne
    dsimp only [notify]
    rw [ite_eq_right ne]

theorem vacant (caller key : Nat) (c : Count) (s : State S) (absent : s.waiting key = []) :
    let (n,t) := notify caller key c s
    n = 0 ∧ t.extra = s.extra ∧ t.events = s.events ∧ ∀ k, t.waiting k = s.waiting k := by
  dsimp only [notify]
  rw [absent,empty]
  refine ⟨rfl,rfl,List.append_nil _,?_⟩
  intro k
  by_cases same : k = key
  · rw [ite_eq_left same,same,absent]
  · rw [ite_eq_right same]

end JsProof.Test262.AtomicNotify
