import ObjectRegExpSpaceMember

/-! The first equal numeric element is returned, including in
the presence of duplicates. The Number result of the actual dense
indexOf call compares nonnegative exactly on membership. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 5000
namespace JsProof.Objects.RegExpSpaceTable
open ArraySearch (Query Visits)
open Values (Number)

def Remaining (xs : List Nat) (i : Nat) (rest : List Nat) :=
  i + rest.length = xs.length ∧ rest.all (fun x => decide (x < 65536)) = true ∧
    ∀ k, Arrays.slot (cells xs) (i+k) = Arrays.slot (cells rest) k

theorem Remaining.next (ok : Remaining xs i (v::vs)) : Remaining xs (i+1) vs := by
  obtain ⟨len,safe,same⟩ := ok
  refine ⟨?_,(Bool.and_eq_true_iff.mp safe).2,fun k => ?_⟩
  · rw [Nat.add_assoc,Nat.add_comm 1];exact len
  · rw [Nat.add_assoc,Nat.add_comm 1,same];rfl

theorem Remaining.step (ok : Remaining xs i (v::vs)) (dense : Dense xs) (u : Nat) :
    let q := search xs.length u
    i < q.window.count ∧ q.atPosition (heap xs) i = some (.normal (some (number v)),heap xs) := by
  have inside : i < xs.length := by
    rw [← ok.1,List.length_cons,Nat.add_succ]
    exact Nat.succ_le_succ (Nat.le_add_right ..)
  refine ⟨inside,?_⟩
  change ArraySearch.probe library .indexOf (heap xs) 3 (0+i) = _
  rw [Nat.zero_add]
  exact found dense inside (ok.2.2 0)

theorem halt (small : v < 65536) (unit : u < 65536) (n i : Nat) :
    (search n u).stop i (.normal (some (number v))) =
      if v = u then some (.normal (some i)) else none := by
  change (if (Number.ofNat v).strictEqual (.ofNat u) then
    some (Completion.normal (some (0+i))) else none) = _
  simp only [Nat.zero_add,strict small unit]

theorem visits (valid : Dense xs) (unit : u < 65536) (ok : Remaining xs i rest) :
    ∃ pos ks, Visits (search xs.length u) (heap xs) i ⟨.normal pos,heap xs,ks⟩ ∧
      pos.isSome = present u rest := by
  induction rest generalizing i with
  | nil =>
    have endPos : i = xs.length := ok.1
    subst i
    exact ⟨none,[],.done (Nat.lt_irrefl _),rfl⟩
  | cons v vs ih =>
    obtain ⟨before,probe⟩ := ok.step valid u
    have small : v < 65536 := of_decide_eq_true (Bool.and_eq_true_iff.mp ok.2.1).1
    have decideStep := halt small unit xs.length i
    by_cases yes : v = u
    · subst v
      rw [ite_eq_left rfl] at decideStep
      exact ⟨some i,_,.stop before probe decideStep,by rw [present,show (u == u) = true from Nat.beq_refl _];rfl⟩
    · rw [ite_eq_right yes] at decideStep
      obtain ⟨pos,ks,more,agrees⟩ := ih ok.next
      have different : (u == v) = false :=
        Bool.eq_false_iff.mpr (fun h => yes (Nat.eq_of_beq_eq_true h).symm)
      refine ⟨pos,_,.more before probe decideStep more,?_⟩
      rw [present,different]
      exact agrees

def returned : Option Nat → Number
  | some i => .ofNat i
  | none => .ofInt (-1)

theorem nonnegative (i : Option Nat) : (returned i).ge .posZero = i.isSome := by
  cases i with
  | none => rfl
  | some j => exact Number.natural_nonnegative j

def Answered (xs : List Nat) (u : Nat) (hit : Bool) :=
  ∃ n, ArraySearch.invoke library (heap xs) (request u) xs.length =
    some (.normal (.primitive (.number n)),heap xs) ∧ n.ge .posZero = hit

theorem answered (ok : Dense xs) (unit : u < 65536) : Answered xs u (present u xs) := by
  have rest : Remaining xs 0 xs :=
    ⟨Nat.zero_add _,ok.units,fun k => by rw [Nat.zero_add]⟩
  obtain ⟨pos,ks,run,yes⟩ := visits ok unit rest
  refine ⟨returned pos,ArraySearch.invoke_iff.mpr
    ⟨_,.ready (prepared ok u) run,run.bound,?_⟩,(nonnegative pos).trans yes⟩
  cases pos <;> rfl

end JsProof.Objects.RegExpSpaceTable
