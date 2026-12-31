import ObjectIntlSubsecondRangeRows

/-!
Drive every typed zip result through one resumable generator.
Each yield precedes a three-binding destructuring and three equality
observations. The final next validates the cursor and terminates.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Subsecond.Range
open NumberSpan (Item refs)
open DateFraction (inspect Resume point triple Destructured)
open ArrayJoin (item)

def sizeAt (xs : List Item) (id : Nat) :=
  inspect (memory xs) id Assign.lengthKey (ArrayCallback.indexValue xs.length)

inductive Visits (xs : List Item) : Nat → List Item → Prop where
  | done : i = xs.length → sizeAt xs 0 → Resume xs.length (point i) none .done → Visits xs i []
  | step : i < xs.length → sizeAt xs 0 → item xs i = some p →
      Resume xs.length (point i) (some (triple xs.length i)) (point (i+1)) →
      Destructured xs.length i → Compared xs i p →
      Visits xs (i+1) tail → Visits xs i (p::tail)

variable {xs : List Item}

theorem sizeAtKey {j k} (node : (memory xs).node j = some (dense xs k)) :
    sizeAt xs j := by
  have own : (dense xs k).own Assign.lengthKey = some (Arrays.lengthDesc xs.length true) := by
    change some (Arrays.lengthDesc (refs k xs).length true) = _
    rw [NumberSpan.count]
  exact fun _ => ⟨_,.own node own,.data⟩

theorem visits (small : xs.length ≤ Arrays.maxLength) (size : sizeAt xs 0)
    (k : Nat) (rest : List Item) (exactSize : k+rest.length = xs.length)
    (indexed : ∀ j, item xs (k+j) = item rest j) : Visits xs k rest := by
  induction rest generalizing k with
  | nil =>
    have eq : k = xs.length := exactSize
    cases eq.symm
    exact .done rfl size (DateFraction.last _)
  | cons p ps ih =>
    have hit : item xs k = some p := indexed 0
    have tail : k+1+ps.length = xs.length := by rw [Nat.add_assoc,Nat.add_comm 1];exact exactSize
    have inside : k < xs.length := Nat.le_trans (Nat.le_add_right (k+1) _) (Nat.le_of_eq tail)
    refine .step inside size hit (DateFraction.more inside) (DateFraction.destructured ..)
      (compared small hit inside) (ih _ tail ?_)
    intro j
    rw [Nat.add_assoc,Nat.add_comm 1]
    exact indexed (j+1)

structure Zipped (xs : List Item) : Prop where
  allocated : ∀ base, Arrays.literal none ((refs base xs).map some) = some (dense xs base)
  equalLength : sizeAt xs 0 ∧ sizeAt xs 1
  loop : Visits xs 0 xs

theorem zipped (small : xs.length ≤ Arrays.maxLength) : Zipped xs := by
  have left : sizeAt xs 0 := sizeAtKey (k:=2) rfl
  refine ⟨?_,⟨left,sizeAtKey (k:=2+xs.length) rfl⟩,
    visits small left 0 xs (Nat.zero_add _) (fun j => by rw [Nat.zero_add])⟩
  intro base
  have good : (refs base xs).length ≤ Arrays.maxLength := by rw [NumberSpan.count];exact small
  rw [Arrays.literal,List.length_map,ite_eq_left good]
  rfl

end JsProof.Objects.Intl.Subsecond.Range
