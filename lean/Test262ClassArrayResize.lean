import Test262ClassArrayRead

/-!
Value-only writes to writable lengths with a nonnegative integer RHS.
A successful shrink removes every pre-existing array index at or above
the requested length and preserves all earlier indices.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassArray
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put Brand)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assign (indexKey lengthKey)

def resized (h : World) (id n : Nat) : Option World := do
  guard (h.extra.arrays.contains id)
  guard (decide (n ≤ Arrays.maxLength))
  let o ← h.node id
  let (old,true) ← Arrays.lengthOf o | none
  let (true,after) := Arrays.resize o old n | none
  return h.setNode id after

def Resized (h : World) (id n : Nat) (t : World) :=
  h.extra.arrays.contains id = true ∧ n ≤ Arrays.maxLength ∧
    Arrays.asLength (Number.ofNat n) = some n ∧
    ∃ o old after, h.node id = some o ∧ Arrays.lengthOf o = some (old,true) ∧
      Arrays.resize o old n = (true,after) ∧ t = h.setNode id after

def resize (h : World) (name : String) (n : Nat) : Option World := do
  let .object id ← ObjectBox.lookup h name | none
  resized h id n

def Changed (h : World) (name : String) (n : Nat) (t : World) :=
  ∃ id, ObjectBox.lookup h name = some (.object id) ∧ Resized h id n t

variable {h t : World} {id n : Nat} {name : String}

theorem resized_iff : resized h id n = some t ↔ Resized h id n t := by
  constructor
  · intro ok
    obtain ⟨_,registered,ok⟩ := unpack ok
    obtain ⟨_,bound,ok⟩ := unpack ok
    obtain ⟨o,node,ok⟩ := unpack ok
    obtain ⟨⟨old,w⟩,read,done⟩ := unpack ok
    cases w with
    | false => cases done
    | true =>
      dsimp only at done
      cases result : Arrays.resize o old n with
      | mk b after =>
        rw [result] at done
        cases b <;> cases done
        have small := of_decide_eq_true (guarded bound)
        exact ⟨guarded registered,small,Arrays.asLength_natural small,_,_,_,node,read,result,rfl⟩
  · rintro ⟨registered,small,_,_,_,_,node,read,result,rfl⟩
    exact repack (x := ()) (by rw [registered];rfl)
      (repack (x := ()) (by rw [decide_eq_true small];rfl)
        (repack node (repack read (by dsimp only;rw [result];rfl))))

theorem resize_iff : resize h name n = some t ↔ Changed h name n t := by
  constructor
  · intro ok
    obtain ⟨v,ref,done⟩ := unpack ok
    cases v with
    | object _ => exact ⟨_,ref,resized_iff.mp done⟩
    | _ => cases done
  · rintro ⟨_,ref,done⟩
    exact repack ref (resized_iff.mpr done)

theorem Resized.effect (ok : Resized h id n t) :
    ∃ before old after, h.node id = some before ∧ Arrays.lengthOf before = some (old,true) ∧
      t.node id = some after ∧ Arrays.lengthOf after = some (n,true) ∧
      (∀ k, k ≠ lengthKey → Arrays.eligible n k = false → after.own k = before.own k) ∧
      (n < old → ∀ k, (before.own k).isSome = true → Arrays.eligible n k = true →
        after.own k = none) := by
  obtain ⟨_,small,_,_,_,_,before,old,resized,rfl⟩ := ok
  refine ⟨_,_,_,before,old,Heap.node_setNode before _,Arrays.resize_length small resized,
    fun _ other keep => Arrays.resize_frame other keep resized,?_⟩
  intro smaller k existed outside
  rw [Arrays.resize_shrink smaller resized]
  exact Arrays.eraseAll_removed _ (Arrays.mem_deletions.mpr ⟨existed,Arrays.eligible_iff.mp outside⟩)
end JsProof.Test262.ClassArray
