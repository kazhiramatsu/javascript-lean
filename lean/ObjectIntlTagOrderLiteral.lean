import ObjectEnumerateRows
import ObjectIntlCanonicalList

/-!
Object literals with fresh enumerable non-index keys in source order.
Reject duplicate keys, index-like names and the special prototype setter
before applying this ordinary data-property rule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TagOrder
open Values (Text)
open Enumerate (Fields Visible namesOf)
open Options (ascii)

def install (o : Object) : Fields → Object
  | [] => o
  | (k,v)::xs => install (o.put (.string k) (.fresh v)) xs

def ordinary : Fields → Bool
  | [] => true
  | (k,_)::xs =>
    decide (k ≠ ascii "__proto__" ∧ (Objects.Key.string k).arrayIndex = none) &&
      !Canonical.admitted k (xs.map Prod.fst) && ordinary xs

variable {xs : Fields} {p : Option ObjectId}

theorem listed (x : Text) (xs : Fields) :
    x ∈ xs.map Prod.fst ↔ .string x ∈ namesOf xs := by
  induction xs with
  | nil => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩
  | cons y ys ih =>
    change x ∈ y.1::ys.map Prod.fst ↔ Objects.Key.string x ∈ .string y.1::namesOf ys
    rw [List.mem_cons,List.mem_cons,ih,Objects.Key.string.injEq]

theorem not_used (o : Object) {k : Objects.Key} (miss : k ∉ namesOf xs) :
    (install o xs).own k = o.own k := by
  induction xs generalizing o with
  | nil => rfl
  | cons x xs ih =>
    have diff : k ≠ Objects.Key.string x.1 := fun eq => miss (eq ▸ List.Mem.head _)
    exact (ih _ (fun m => miss (.tail _ m))).trans (Object.own_put_other _ diff _)

structure Defined (o : Object) (xs : Fields) : Prop where
  order : (install o xs).creationOrder = o.creationOrder ++ namesOf xs
  visible : Visible (install o xs) xs
  rank : ∀ k ∈ namesOf xs, k.rank = 4294967295
  unique : (namesOf xs).Nodup

theorem install_ok (o : Object) (valid : ordinary xs = true)
    (free : ∀ k ∈ namesOf xs, o.own k = none) : Defined o xs := by
  induction xs generalizing o with
  | nil => exact ⟨(List.append_nil _).symm, (by intro _ bad;cases bad),
      (by intro _ bad;cases bad),.nil⟩
  | cons pair xs ih =>
    obtain ⟨k,v⟩ := pair
    rw [ordinary,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      Bool.not_eq_true'] at valid
    have absent : Objects.Key.string k ∉ namesOf xs := by
      intro mem
      have hit := Canonical.admits_iff.mpr ((listed k _).mpr mem)
      rw [valid.1.2] at hit; cases hit
    have openSlot := free _ (.head _)
    have rest := ih (o.put (.string k) (.fresh v)) valid.2 (by
      intro key member
      have ne : key ≠ Objects.Key.string k := by
        intro eq
        exact absent (eq ▸ member)
      rw [Object.own_put_other _ ne,free _ (.tail _ member)])
    refine ⟨?_,?_,?_,List.nodup_cons.mpr ⟨absent,rest.unique⟩⟩
    · rw [install,rest.order,Object.creationOrder_put,openSlot]
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,List.append_assoc,
        List.singleton_append]
      rfl
    · intro x mem
      rcases List.mem_cons.mp mem with rfl|member
      · rw [install,not_used _ absent]
        exact Object.own_put _ _ _
      exact rest.visible _ member
    · intro key mem
      rcases List.mem_cons.mp mem with eq|member
      · change key = Objects.Key.string k at eq
        rw [eq,Objects.Key.rank,valid.1.1.2];rfl
      exact rest.rank _ member

def table (p : Option ObjectId) := install {prototype:=p}

theorem keys (p : Option ObjectId) (valid : ordinary xs = true) :
    (table p xs).ownKeys = namesOf xs ∧ Visible (table p xs) xs := by
  have facts := install_ok {prototype:=p} valid (fun _ _ => rfl)
  have order : (table p xs).creationOrder = namesOf xs := facts.order
  refine ⟨((table p xs).ownKeys_of_ordered ?_).trans order,facts.visible⟩
  rw [order]
  have rank := facts.rank
  clear order
  generalize namesOf xs = ns at *
  induction ns with
  | nil => exact .nil
  | cons k ns ih =>
    refine .cons ?_ (ih (fun j m => rank j (.tail _ m)))
    intro j member
    rw [rank k (.head _),rank j (.tail _ member)]; exact Nat.le_refl _

end JsProof.Objects.Intl.TagOrder
