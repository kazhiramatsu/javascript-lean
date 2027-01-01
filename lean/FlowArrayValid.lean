import FlowHeap

/-!
Arrays accepted as genuine JavaScript inputs. Every slot key is a valid
UTF-16 decimal string. Repeated holes create no property. Re-tagging the
new object leaves the old graph unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
open Objects (Descriptor Object Reach DecimalTail)
open Objects.Assign (lengthKey indexKey)
open Objects.Arrays (maxLength build cells lengthDesc)

theorem decimal_tail {a n : Nat} {s : Values.Text}
    (path : DecimalTail a s n) (positive : 0 < a) :
    Values.Text.Valid s ∧ a + s.length ≤ n := by
  induction path with
  | done => exact ⟨(fun _ bad => by cases bad),Nat.le_refl _⟩
  | @more u a rest n _ hi tail ih =>
    have bump : a + 1 ≤ 10*a+(u-48) := by
      apply Nat.le_trans (Nat.add_le_add_left positive a)
      rw [← Nat.two_mul]
      exact Nat.le_trans (Nat.mul_le_mul_right a (by decide : 2 ≤ 10)) (Nat.le_add_right _ _)
    obtain ⟨ok,len⟩ := ih (Nat.lt_trans positive (Nat.lt_of_succ_le bump))
    constructor
    · intro c mem
      cases mem with
      | head => exact Nat.lt_of_le_of_lt hi (by decide)
      | tail _ hit => exact ok c hit
    · rw [List.length_cons,Nat.add_succ,← Nat.succ_add]
      exact Nat.le_trans (Nat.add_le_add_right bump _) len

theorem index_valid {k : Key} {n : Nat} (hit : k.arrayIndex = some n) : k.Valid := by
  obtain ⟨small,decimal⟩ := (Objects.Key.arrayIndex_iff k n).mp hit
  cases k with
  | symbol => trivial
  | string s =>
    cases s with
    | nil => cases decimal
    | cons u tail =>
      rcases decimal with ⟨rfl,rfl,_⟩ | ⟨lo,hi,trace⟩
      · exact (Values.Datum.wellFormed_iff (.text [48])).mp rfl
      · have one : 1 ≤ u-48 := (Nat.le_sub_iff_add_le (Nat.le_of_succ_le lo)).mpr lo
        obtain ⟨ok,len⟩ := decimal_tail trace one
        constructor
        · intro c mem
          cases mem with
          | head => exact Nat.lt_of_le_of_lt hi (by decide)
          | tail _ hit => exact ok c hit
        · rw [List.length_cons,← Nat.add_comm 1]
          exact Nat.le_trans (Nat.add_le_add_right one _) (Nat.le_trans len
            (Nat.le_trans (Nat.le_of_lt small) (by decide)))

variable {m : Module} {o : Object} {h : Heap} {n i : Nat}

theorem Extension.tag (ext : Extension m h) (ok : RecordOK m h o)
    (length : o.own lengthKey = some (lengthDesc n true)) (small : n ≤ maxLength)
    (fits : Objects.Arrays.Fits o n) : Extension m (ArrayStore.append h o) := by
  let next := (h.allocate o).2
  have before : Extension m next := ext.allocate ok
  have project {i j} (path : Reach (ArrayStore.append h o) i j) : Reach next i j := by
    induction path with
    | edge node parent => exact .edge node parent
    | step node parent _ ih => exact .step node parent ih
  refine ⟨before.registry,?_,fun j reach => before.acyclic j (project reach),
    before.prototypes,before.unique,?_,.tail _ ext.prototypeArray,?_,ext.lexical,ext.closedPrivate,ext.noProxies,
    ext.noErrors⟩
  · intro j obj hit
    have valid := before.linked j obj hit
    cases hp : obj.prototype <;> rw [hp] at valid <;> exact valid
  · intro obj mem k d pair
    obtain ⟨valid,field⟩ := before.properties obj mem k d pair
    refine ⟨valid,?_⟩
    cases d with
    | accessor => exact field
    | data v _ _ _ => cases v <;> exact field
  · intro j mem
    cases mem with
    | head => exact ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) ext.after_intrinsics),
        ext.fresh o,o,n,true,h.node_allocate o,length,small,fits⟩
    | tail _ rest => exact before.tagged j rest

namespace InputArray

def Allowed (h : Heap) (xs : List (Option Val)) : Prop :=
  ∀ v, some v ∈ xs → validValue h v

variable {xs : List (Option Val)} {k : Key} {d : Descriptor}

theorem member (small : n + xs.length ≤ maxLength) (mem : (k,d) ∈ cells n xs) :
    ∃ i v, n ≤ i ∧ i < n + xs.length ∧ k = indexKey i ∧ d = .fresh v ∧ some v ∈ xs := by
  induction xs generalizing n with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at small ⊢
    have tail (seen : (k,d) ∈ cells (n+1) xs) :
        ∃ i v, n ≤ i ∧ i < n+1+xs.length ∧ k = indexKey i ∧ d = .fresh v ∧
          some v ∈ x::xs := by
      obtain ⟨j,v,lo,hi,key,desc,fromList⟩ := ih small seen
      exact ⟨j,v,Nat.le_trans (Nat.le_succ n) lo,hi,key,desc,.tail _ fromList⟩
    cases x with
    | none => exact tail mem
    | some y =>
      cases mem with
      | head => exact ⟨n,y,Nat.le_refl _,Nat.le_add_right _ _,rfl,rfl,.head _⟩
      | tail _ rest => exact tail rest

theorem key_mem {ps : List (Key × Descriptor)} (mem : k ∈ ps.map Prod.fst) :
    ∃ d, (k,d) ∈ ps := by
  induction ps with
  | nil => cases mem
  | cons pair ps ih =>
    obtain ⟨name,d⟩ := pair
    cases mem with
    | head => exact ⟨d,.head _⟩
    | tail _ tail =>
      obtain ⟨v,hit⟩ := ih tail
      exact ⟨v,.tail _ hit⟩

theorem indices (small : n + xs.length ≤ maxLength)
    (mem : k ∈ (cells n xs).map Prod.fst) :
    ∃ i, n ≤ i ∧ i < n + xs.length ∧ k.arrayIndex = some i := by
  obtain ⟨d,entry⟩ := key_mem mem
  obtain ⟨j,_,lo,hi,rfl,_⟩ := member small entry
  exact ⟨j,lo,hi,Objects.Arrays.indexKey_parses (Nat.lt_of_lt_of_le hi small)⟩

theorem distinct (small : n + xs.length ≤ maxLength) : ((cells n xs).map Prod.fst).Nodup := by
  induction xs generalizing n with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at small
    cases x with
    | none => exact ih small
    | some v =>
      apply List.Pairwise.cons _ (ih small)
      intro k mem eq
      obtain ⟨j,lo,hi,idx⟩ := indices small mem
      change indexKey n = k at eq
      cases eq
      have inside := Nat.le_trans lo (Nat.le_of_lt hi)
      cases Option.some.inj ((Objects.Arrays.indexKey_parses (Nat.le_trans inside small)).symm.trans idx)
      exact Nat.lt_irrefl _ lo

end InputArray
end JsProof.Flow
