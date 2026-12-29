import Test262MathRandomObserve

/-!
The stream index advances once after each successful comparison pair. The final failing test leaves the most recent draw in the var binding. All counter values are exact including the first index outside the body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathRandom
open JsProof.Values
open Compound.ArithmeticNumber (sum)

def condition (n limit : Nat) : Bool := (Number.ofInt n).lt (.ofInt limit)

theorem condition_iff (i : n ≤ 2^53) (m : limit ≤ 2^53) :
    condition n limit = true ↔ n < limit := by
  rw [condition,Number.int_lt (i:=(n:Int)) (j:=(limit:Int)) i m,decide_eq_true_eq]
  exact Int.ofNat_lt

theorem increment {n limit : Nat} (room : n < limit) (m : limit ≤ 2^53) :
    sum (.ofInt n) (.ofInt 1) = some (.ofInt (n+1:Nat)) := by
  have enough := Nat.le_trans (Nat.succ_le_of_lt room) m
  rw [Int.natCast_succ]
  exact MathDual.exact_add (i:=(n:Int)) (j:=1) (Nat.le_trans (Nat.le_of_lt room) m) (by decide) enough

def history (p : Program) (display : Number → Text) (stream : Nat → Number) :
    Nat → Nat → List (List Event)
  | _,0 => []
  | i,n+1 => trace p display i (stream i) :: history p display stream (i+1) n

theorem history_count : (history p display stream i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [history,List.length_cons,ih]

inductive Walk (p : Program) (display : Number → Text) (stream : Nat → Number) :
    Nat → Option Number → List (List Event) → Option Number → Prop
  | stop (done : condition i p.bound = false) : Walk p display stream i old [] old
  | step (test : condition i p.bound = true) (observed : Body p display i (stream i) events)
      (update : sum (.ofInt i) (.ofInt 1) = some (.ofInt (i+1:Nat)))
      (next : Walk p display stream (i+1) (some (stream i)) rest final) :
      Walk p display stream i old (events::rest) final

theorem Walk.unique (first : Walk p f stream i old a x) (second : Walk p f stream i old b y) :
    a = b ∧ x = y := by
  induction first generalizing b y with
  | stop done =>
    cases second with
    | stop => exact ⟨rfl,rfl⟩
    | step test => rw [done] at test; cases test
  | step test observed _ _ ih =>
    cases second with
    | stop no => rw [test] at no; cases no
    | step _ obs _ rest =>
      obtain ⟨rfl,rfl⟩ := ih rest
      rw [(body_iff.mp observed).2.2,(body_iff.mp obs).2.2]
      exact ⟨rfl,rfl⟩

def last (stream : Nat → Number) (limit : Nat) (old : Option Number) : Nat → Option Number
  | 0 => old
  | _+1 => some (stream (limit-1))

theorem walk (p : Program) (bounded : p.bound ≤ 2^53) (expected : p.expected = tag "number")
    (f : Number → Text) (ranged : Ranged stream) (old : Option Number)
    (done : i+n = p.bound) :
    Walk p f stream i old (history p f stream i n) (last stream p.bound old n) := by
  induction n generalizing i old with
  | zero =>
    have same : i = p.bound := done
    subst i
    exact .stop (Bool.eq_false_iff.mpr (mt (condition_iff bounded bounded).mp (Nat.lt_irrefl _)))
  | succ n ih =>
    have le := Nat.le_add_right i n
    have inside : i < p.bound := done ▸ Nat.succ_le_succ le
    rw [history]
    refine .step ((condition_iff (Nat.le_trans (Nat.le_of_lt inside) bounded) bounded).mpr inside)
      (body_iff.mpr ⟨ranged i,expected,rfl⟩) (increment inside bounded) ?_
    have continue' := ih (i:=i+1) (some (stream i)) (by rw [Nat.add_right_comm]; exact done)
    cases n with
    | zero =>
      have previous : p.bound-1 = i := by rw [← done]; rfl
      rw [last,previous]
      exact continue'
    | succ => exact continue'

end JsProof.Test262.MathRandom
