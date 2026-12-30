import ObjectIntlRoundGrid

/-!
ApplyUnsignedRoundingMode. The non-exact branch has two distinct
neighbors. Both distances are expressed in the same integer units.
At a halfway point the cardinality is the lower lattice index.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Round
def Tie.choose (i : Nat) : Tie → Nat
  | .zero => i
  | .infinity => i+1
  | .even => if i % 2 = 0 then i else i+1

def select (way : Direction) (i a b : Nat) : Nat :=
  if a = 0 then i else
  match way with
  | .zero => i
  | .infinity => i+1
  | .nearest tie =>
    if a < b then i else if b < a then i+1 else tie.choose i

def pick (way : Direction) (n d : Nat) := select way (n/d) (n%d) (d - n%d)

inductive Chosen (i a b : Nat) : Direction → Nat → Prop where
  | exact {way} (hit : a = 0) : Chosen i a b way i
  | down (miss : 0 < a) : Chosen i a b .zero i
  | up (miss : 0 < a) : Chosen i a b .infinity (i+1)
  | closer {tie} (miss : 0 < a) (near : a < b) : Chosen i a b (.nearest tie) i
  | farther {tie} (miss : 0 < a) (near : b < a) : Chosen i a b (.nearest tie) (i+1)
  | midway {tie} (miss : 0 < a) (equal : a = b) :
      Chosen i a b (.nearest tie) (tie.choose i)

theorem selected (way : Direction) (i a b : Nat) :
    Chosen i a b way (select way i a b) := by
  unfold select
  split
  next yes => exact .exact yes
  next no =>
    have miss := Nat.pos_of_ne_zero no
    cases way with
    | zero => exact .down miss
    | infinity => exact .up miss
    | nearest tie =>
      change Chosen i a b (.nearest tie) (if a < b then i else if b < a then i+1 else tie.choose i)
      split
      next h => exact .closer miss h
      next ab =>
        split
        next h => exact .farther miss h
        next ba => exact .midway miss (Nat.le_antisymm (Nat.le_of_not_lt ba) (Nat.le_of_not_lt ab))

theorem Chosen.neighbor {i a b way k} (pick : Chosen i a b way k) :
    k = i ∨ (0 < a ∧ k = i+1) := by
  cases pick with
  | exact => exact .inl rfl
  | down => exact .inl rfl
  | up ha => exact .inr ⟨ha,rfl⟩
  | closer => exact .inl rfl
  | farther ha => exact .inr ⟨ha,rfl⟩
  | @midway tie ha =>
    cases tie with
    | zero => exact .inl rfl
    | infinity => exact .inr ⟨ha,rfl⟩
    | even =>
      change (if i % 2 = 0 then i else i + 1) = i ∨ 0 < a ∧ (if i % 2 = 0 then i else i + 1) = i + 1
      split
      next => exact .inl rfl
      next => exact .inr ⟨ha,rfl⟩

structure Quantized (way : Direction) (n d k : Nat) : Prop extends Bracket n d where
  applied : Chosen (n / d) (n % d) (d - n % d) way k
  neighbors : k = n / d ∨ k = Round.high n d
  distances : 0 < n % d → n + (d - n % d) = d * Round.high n d

theorem quantized (way n) {d} (pos : 0 < d) : Quantized way n d (pick way n d) := by
  have done : Chosen (n / d) (n % d) (d - n % d) way (pick way n d) := selected ..
  refine ⟨bracket n pos,done,?_,?_⟩
  · rcases done.neighbor with yes | ⟨miss,more⟩
    · exact .inl yes
    · exact .inr (by rw [high,ite_eq_right (Nat.ne_of_gt miss),more])
  · intro miss
    have eq := Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt n pos))
    rw [high,ite_eq_right (Nat.ne_of_gt miss),Nat.mul_succ]
    exact (congrArg (fun k => k + (d - n % d)) (Nat.div_add_mod n d).symm).trans
      ((Nat.add_assoc ..).trans (congrArg (fun k => d * (n / d) + k) eq))

end JsProof.Objects.Intl.Round
