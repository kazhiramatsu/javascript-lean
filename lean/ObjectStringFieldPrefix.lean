import ObjectStringSplit

/-!
Projection from split on an ordinary space, with omitted limit.
All positions count UTF-16 units. The final field may be followed by
arbitrary text containing further separators. No property of that tail
is required to identify the fourth element.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Strings.FieldPrefix
open Values (Text)
open Replacement (First gap)
open Splitting (Split Cuts limit)
open Occurrence (At)

def clean : Text → Bool
  | [] => true
  | u::us => decide (u ≠ 32) && clean us

variable {s a rest : Text} {i : Nat}

theorem absent (part : s.drop i = a ++ rest) (safe : clean a = true) :
    ∀ j, i ≤ j → j < i + a.length → ¬At s [32] j := by
  induction a generalizing i with
  | nil => exact fun j ge lt => False.elim (Nat.not_lt_of_ge ge lt)
  | cons u us ih =>
    rw [clean,Bool.and_eq_true,decide_eq_true_eq] at safe
    intro j ge lt hit
    cases Nat.eq_or_lt_of_le ge with
    | inl eq =>
      cases eq
      have yes := hit.2
      rw [part] at yes
      exact safe.1 (List.cons.inj yes).1
    | inr later =>
      have next : s.drop (i+1) = us ++ rest := by rw [← List.drop_drop,part];rfl
      apply ih next safe.2 j later _ hit
      rw [Nat.add_right_comm]
      exact lt

theorem first (part : s.drop i = a ++ 32::rest) (safe : clean a = true) :
    First s [32] i (i+a.length) ∧ gap s i (i+a.length) = a ∧
    s.drop (i+a.length+[32].length) = rest := by
  have tail : s.drop (i+a.length) = 32::rest := by
    rw [← List.drop_drop,part,List.drop_left]
  have enough : i+a.length < s.length := by
    apply Nat.lt_of_not_ge
    intro over
    have miss := List.drop_eq_nil_of_le over
    rw [tail] at miss
    cases miss
  refine ⟨⟨Nat.le_add_right ..,⟨enough,?_⟩,absent part safe⟩,?_,?_⟩
  · rw [tail];rfl
  · rw [gap,part,Nat.add_sub_cancel_left,List.take_left]
  · rw [← List.drop_drop,tail];rfl

theorem last (part : s.drop i = a) (safe : clean a = true) (n : Nat) :
    Cuts s [32] i (n+1) [a] := by
  have size : s.length - i = a.length := by rw [← List.length_drop,part]
  have bound : s.length ≤ i + a.length := Nat.sub_le_iff_le_add'.mp (Nat.le_of_eq size)
  have none : ∀ j, i ≤ j → ¬ At s [32] j := by
    intro j ge hit
    have left : s.drop i = a ++ [] := by rw [part,List.append_nil]
    exact absent left safe j ge (Nat.lt_of_lt_of_le hit.1 bound) hit
  have endCut := Cuts.done (n := n) none
  rw [part] at endCut
  exact endCut

def ending : Option Text → Text
  | none => []
  | some tail => 32::tail

theorem finalCut {tail : Option Text} (part : s.drop i = a ++ ending tail)
    (safe : clean a = true) (n : Nat) : ∃ xs, Cuts s [32] i (n+1) (a::xs) := by
  cases tail with
  | none =>
    change s.drop i = a ++ [] at part
    rw [List.append_nil] at part
    exact ⟨[],last part safe n⟩
  | some tail =>
    have seen : s.drop i = a ++ 32::tail := part
    obtain ⟨yes,word,_⟩ := first seen safe
    have enough : s.length < (i+a.length+[32].length) + (s.length+1) :=
      Nat.le_add_left _ _
    have more := Splitting.cuts (Replacement.scan_matches [32] .all enough) (by decide) n
    have before := Cuts.step yes more
    rw [word] at before
    exact ⟨_,before⟩

def line (a b c d : Text) (tail : Option Text) :=
  a ++ 32 :: (b ++ 32 :: (c ++ 32 :: (d ++ ending tail)))

def Fourth (s d : Text) : Prop :=
  ∃ a b c xs, Split s (some [32]) (limit none) (a::b::c::d::xs)

theorem fourth {a b c d : Text} {tail : Option Text}
    (eq : s = line a b c d tail) (aSafe : clean a = true) (bSafe : clean b = true)
    (cSafe : clean c = true) (dSafe : clean d = true) : Fourth s d := by
  have seen : s.drop 0 = a ++ 32 :: (b ++ 32 :: (c ++ 32 :: (d ++ ending tail))) := eq
  obtain ⟨one,aEq,afterA⟩ := first seen aSafe
  obtain ⟨two,bEq,afterB⟩ := first afterA bSafe
  obtain ⟨three,cEq,afterC⟩ := first afterB cSafe
  obtain ⟨xs,four⟩ := finalCut afterC dSafe 4294967291
  have all := Cuts.step one (Cuts.step two (Cuts.step three four))
  rw [aEq,bEq,cEq] at all
  exact ⟨_,_,_,xs,.fields (by decide) all⟩

theorem indexed {d} (pre : Fourth s d) :
    ∃ a b c xs, Splitting.split s (some [32]) (limit none) = a::b::c::d::xs := by
  obtain ⟨a,b,c,xs,got⟩ := pre
  exact ⟨a,b,c,xs,Splitting.split_iff.mpr got⟩

end JsProof.Objects.Strings.FieldPrefix
