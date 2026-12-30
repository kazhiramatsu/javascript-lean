import ObjectIntlDurationAgreement

/-!
Bound the dense array independently of any expected output. There are at most ten buckets, each with at most five pieces. Limit only the lower-level NumberFormat parts used by the plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
namespace Capacity

def Shape (gs : List Group) (n : Nat) :=
  gs.length ≤ n ∧ ∀ g, g ∈ gs → g.length ≤ 5

theorem clock (seps s d k sign) : (Spec.clock seps s d k sign).length ≤ 5 := by
  unfold Spec.clock
  cases a : Spec.shown s d k with
  | mk h m v => cases h <;> cases m <;> cases v <;> exact of_decide_eq_true rfl

theorem standalone {s d k sign g} (eq : Spec.standalone s d k sign = some g) :
    g.length ≤ 5 := by
  have once (cond : Bool) (p : Piece) (h : (if cond then some [p] else none) = some g) :
      g.length ≤ 5 := by
    cases cond
    · cases h
    · cases h;exact of_decide_eq_true rfl
  exact once _ _ (show (if showZero s k || decide (amount d k * billion +
    (if Spec.nextFraction s k then Spec.fraction s d else 0) ≠ 0)
      then some [Spec.component s d k sign (amount d k * billion +
        if Spec.nextFraction s k then Spec.fraction s d else 0) (Spec.nextFraction s k)] else none)
      = some g from eq)

theorem more {gs n} (h : Shape gs n) (s d k sign) :
    Shape ((Spec.standalone s d k sign).toList ++ gs) n.succ := by
  cases eq : Spec.standalone s d k sign with
  | none => exact ⟨Nat.le_succ_of_le h.1,h.2⟩
  | some g =>
    refine ⟨Nat.succ_le_succ h.1,?_⟩
    intro x hx
    cases hx with
    | head => exact standalone eq
    | tail _ t => exact h.2 x t

theorem steps (seps s d sign ks) : Shape (Spec.walk seps s d sign ks) ks.length := by
  induction ks generalizing sign with
  | nil => exact ⟨Nat.zero_le _,fun _ a => by cases a⟩
  | cons k ks ih =>
    rw [Spec.walk,List.length_cons]
    cases n : Styles.numeric (setting s k).style with
    | true =>
      rw [ite_eq_left rfl]
      dsimp only
      split
      · exact ⟨Nat.zero_le _,fun _ a => by cases a⟩
      · refine ⟨Nat.succ_le_succ (Nat.zero_le _),?_⟩
        intro g hit
        cases hit with
        | head => exact clock ..
        | tail _ t => cases t
    | false =>
      dsimp only [Bool.false_eq_true,ite_false]
      apply more
      cases Spec.nextFraction s k with
      | false => exact ih _
      | true => exact ⟨Nat.zero_le _,fun _ a => by cases a⟩

def Atomic (e : Environment) (g : Group) :=
  ∀ n, Piece.number n ∈ g → (e.number n).length ≤ 65536

def Sized (e : Environment) (p : Plan) :=
  ∀ g, g ∈ p.blocks → Atomic e g

theorem group (e : Environment) {g : Group} (h : Atomic e g) :
    (g.flatMap (write e)).length ≤ 65536 * g.length := by
  induction g with
  | nil => exact Nat.zero_le _
  | cons piece ps ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm _ 65536]
    refine Nat.add_le_add ?_ (ih (fun n t => h n (.tail _ t)))
    cases piece with
    | separator => exact of_decide_eq_true rfl
    | number n => rw [write,List.length_map];exact h n (.head _)

theorem emitted {xs ps out} (h : Consumed xs ps out)
    (ok : ∀ x, x ∈ xs → x.length ≤ 327680) :
    out.length ≤ 327680 * ps.length := by
  induction h with
  | done => exact Nat.zero_le _
  | separator _ ih =>
    rw [List.length_cons,List.length_cons,Nat.mul_succ]
    exact Nat.add_le_add (ih ok) (by decide)
  | element _ ih =>
    rw [List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm _ 327680]
    exact Nat.add_le_add (ok _ (.head _)) (ih (fun x m => ok x (.tail _ m)))

theorem listed {e : Environment} {gs : List Group}
    (bound : ∀ g, g ∈ gs → g.length ≤ 5) (size : ∀ g, g ∈ gs → Atomic e g)
    {x} (h : x ∈ gs.map (fun g => g.flatMap (write e))) : x.length ≤ 327680 := by
  induction gs with
  | nil => cases h
  | cons g gs ih =>
    cases h with
    | head =>
      exact Nat.le_trans (group e (size g (.head _)))
        (Nat.mul_le_mul_left 65536 (bound g (.head _)))
    | tail _ q => exact ih (fun k m => bound k (.tail _ m)) (fun k m => size k (.tail _ m)) q

theorem limit {e : Environment} {p : Plan} {seps s d} (spec : Spec.build seps s d = p)
    (size : Sized e p) : (Spec.parts e p).length ≤ Arrays.maxLength := by
  have valid : Shape p.blocks 10 := by
    rw [← spec]
    exact steps seps s d true Styles.ordered
  have all : ∀ x, x ∈ buckets e p → x.length ≤ 327680 := by
    intro x h
    exact listed valid.2 size h
  have small : (list e p).length ≤ 40 := by
    refine Nat.le_trans (ListParts.bounded ..) ?_
    rw [List.length_map,buckets,List.length_map]
    exact Nat.mul_le_mul_left _ valid.1
  exact Nat.le_trans (emitted (expansion e p).1 all)
    (Nat.le_trans (Nat.mul_le_mul_left _ small) (by decide))

end Capacity

end JsProof.Objects.Intl.Duration.Render
