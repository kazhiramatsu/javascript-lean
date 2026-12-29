import Test262AsyncAtomicPairOrder

/-!
Stable sorting of dense report arrays. The result on text inputs is independent of the permutation of reports. This proof uses the actual ArraySort key decoration and ordering relation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicBatch
open Values (Text)
open Objects.ArraySort (SortKey Entry Before sorted Ordered decorate ordered decorated sorted_iff)
open AsyncAtomicPair (boxed textual)

/-- Values sorted by a key projection that is injective on its domain.
Equal report strings therefore need no tie-breaking at the value level. -/
def Earlier (x y : Objects.Value) :=
  ∃ a b, textual x = some a ∧ textual y = some b ∧ Objects.ArraySort.le a b = true

theorem textual_injective (one : textual x = some k) (two : textual y = some k) :
    x = y := by
  cases x with
  | object | symbol => cases one
  | primitive x =>
    cases x <;> cases one
    cases y with
    | object | symbol => cases two
    | primitive y => cases y <;> cases two; rfl

theorem Earlier.antisymm (a : Earlier x y) (b : Earlier y x) : x = y := by
  obtain ⟨k,j,xk,yj,first⟩ := a
  obtain ⟨j',k',yj',xk',second⟩ := b
  cases yj.symm.trans yj'
  cases xk.symm.trans xk'
  cases Objects.ArraySort.antisymm first second
  exact textual_injective xk yj

theorem entry_source {xs : List Entry} (ok : v ∈ xs.map Entry.value) :
    ∃ x ∈ xs, x.value = v := by
  induction xs with
  | nil => cases ok
  | cons x xs ih =>
    cases ok with
    | head => exact ⟨x,.head _,rfl⟩
    | tail _ more =>
      obtain ⟨y,inside,eq⟩ := ih more
      exact ⟨y,.tail _ inside,eq⟩

theorem key_order {xs : List Entry} (sorted : xs.Pairwise Before)
    (ok : ∀ e ∈ xs, textual e.value = some e.key) :
    (xs.map Entry.value).Pairwise Earlier := by
  induction xs with
  | nil => exact .nil
  | cons e xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    refine .cons ?_ (ih rest (fun x mem => ok x (.tail _ mem)))
    intro v member
    obtain ⟨x,inside,rfl⟩ := entry_source member
    exact ⟨e.key,x.key,ok e (.head _),ok x (.tail _ inside),(first x inside).1⟩

theorem ordered_output (ok : Ordered textual xs ys) : ys.Pairwise Earlier := by
  obtain ⟨es,sorted,read,stable,rfl⟩ := ok
  exact key_order stable.2
    (fun e mem => ((decorated read).2.2 e (stable.1.mem_iff.mp mem)).2)

theorem unique {xs ys : List Objects.Value} (same : xs.Perm ys) (left : xs.Pairwise Earlier) (right : ys.Pairwise Earlier) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => exact same.symm.eq_nil.symm
  | cons x xs ih =>
    cases ys with
    | nil => cases same.eq_nil
    | cons y ys =>
      obtain ⟨low,tail⟩ := List.pairwise_cons.mp left
      obtain ⟨first,rest⟩ := List.pairwise_cons.mp right
      have eq : x = y := by
        rcases List.mem_cons.mp (same.mem_iff.mp (.head _)) with equal | belongs
        · exact equal
        rcases List.mem_cons.mp (same.mem_iff.mpr (.head _)) with equal | present
        · exact equal.symm
        exact (low y present).antisymm (first x belongs)
      subst y
      exact congrArg (List.cons x) (ih same.cons_inv tail rest)

theorem mapped {α β : Type} {xs ys : List α} (f : α → β) (ok : xs.Perm ys) :
    (xs.map f).Perm (ys.map f) := by
  induction ok with
  | nil => exact .nil
  | cons _ _ ih => exact .cons _ ih
  | swap => exact .swap _ _ _
  | trans _ _ a b => exact a.trans b

theorem decorated_text (xs : List Text) (i : Nat) :
    ∃ es, decorate textual i (xs.map boxed) = some es := by
  induction xs generalizing i with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨es,rest⟩ := ih (i+1)
    refine ⟨⟨.text x,i,boxed x⟩::es,?_⟩
    rw [List.map_cons,decorate,rest]
    rfl

theorem reordered {xs ys : List Text} (valid : Ordered textual (ys.map boxed) (ys.map boxed))
    (same : xs.Perm ys) : Ordered textual (xs.map boxed) (ys.map boxed) := by
  obtain ⟨es,read⟩ := decorated_text xs 0
  have stable := ordered (decorated read).2.1
  have out : Ordered textual (xs.map boxed) ((Objects.ArraySort.order es).map Entry.value) :=
    ⟨_,_,read,stable,rfl⟩
  have eq := unique (out.perm.trans (mapped boxed same)) (ordered_output out)
    (ordered_output valid)
  rw [← eq]
  exact out

end JsProof.Test262.AtomicBatch
