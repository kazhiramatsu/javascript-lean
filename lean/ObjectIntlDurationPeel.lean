import ObjectIntlDurationSeven

/-!
At each smaller unit the BigInt quotient is nonnegative and remains
an exactly representable Number. The remainder is updated from the BigInt
quotient, never from a floating point estimate. This invariant holds for
arbitrary lengths and orderings of the non-calendar unit list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration
open JsProof.Test262.NumberOps (Exact)

structure State where
  remaining : Nat
  parts : Parts

def State.amount (s : State) (k : Axis) := s.remaining / k.scale
def State.step (s : State) (k : Axis) : State :=
  ⟨s.remaining - s.amount k*k.scale,s.parts.set k (s.amount k)⟩
def State.walk (s : State) (ks : List Axis) := ks.foldl State.step s
def State.Live (s : State) := Precise s.parts ∧ s.remaining < 2^53

structure Deposit (s : State) (k : Axis) : Prop where
  scale : 0 < k.scale
  quotient : (Int.ofNat s.remaining).tdiv k.scale = Int.ofNat (s.amount k)
  encoded : Exact (.number (.ofNat (s.amount k))) (Int.ofNat (s.amount k))
  preserved : s.amount k * k.scale + (s.step k).remaining = s.remaining
  saved : (s.step k).parts.read k = s.amount k
  untouched : ∀ j, j ≠ k → (s.step k).parts.read j = s.parts.read j
  live : (s.step k).Live

inductive Deposits : State → List Axis → State → Prop where
  | done : s.Live → Deposits s [] s
  | next : Deposit s k → Deposits (s.step k) ks t → Deposits s (k::ks) t

theorem Deposit.make {s : State} (ok : s.Live) {k : Axis} (valid : 0 < k.scale) :
    Deposit s k := by
  have bound : s.amount k ≤ 2^53 := Nat.le_trans
    (Nat.le_trans (Nat.le_mul_of_pos_right _ valid)
      (Nat.div_mul_le_self s.remaining k.scale)) (Nat.le_of_lt ok.2)
  have exactVal := within bound
  refine ⟨valid,rfl,exactVal.exact,Nat.add_sub_of_le (Nat.div_mul_le_self _ _),
    ?_,?_,ok.1.set k exactVal,Nat.lt_of_le_of_lt (Nat.sub_le _ _) ok.2⟩
  · change (if k = k then s.amount k else _) = _
    rw [ite_eq_left rfl]
  · intro j ne
    change (if j = k then _ else s.parts.read j) = _
    rw [ite_eq_right ne]

def proper (ks : List Axis) :=
  ks.all fun k => decide (0 < k.scale)

theorem deposits {s : State} (ok : s.Live) {ks : List Axis} (allowed : proper ks = true) :
    Deposits s ks (s.walk ks) := by
  induction ks generalizing s with
  | nil => exact .done ok
  | cons k ks ih =>
    rw [proper,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at allowed
    have valid := Deposit.make ok allowed.1
    exact .next valid (ih valid.live allowed.2)

theorem Deposits.live {s ks t} (done : Deposits s ks t) : t.Live := by
  induction done with
  | done ok => exact ok
  | next _ _ rest => exact rest

end JsProof.Objects.Intl.Duration
