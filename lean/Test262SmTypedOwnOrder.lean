import ObjectArraySortDenseRun

/-!
A stable sort of primitive own-key strings has a unique UTF-16 value order even when intrinsic initialization uses another creation order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedOwn
open Objects ArraySort Values
abbrev V := Objects.Value

-- The default comparator sees only primitive strings. This rejects every
-- unsupported key rather than attempting a user-defined conversion.
def byText : Keyer
  | .primitive (.text s) => some (.text s)
  | _ => none

def Forward (x y : V) :=
  ∃ u v, byText x = some u ∧ byText y = some v ∧ le u v = true

theorem injective {a b k} (left : byText a = some k) (right : byText b = some k) : a = b := by
  have exactValue : ∀ x, byText x = some k → x =
      (match k with | .text s => Value.primitive (.text s) | _ => .undef) := by
    intro x hit
    cases x with
    | primitive p => cases p <;> cases hit <;> rfl
    | _ => cases hit
  exact (exactValue _ left).trans (exactValue _ right).symm

theorem Forward.agree {x y} (a : Forward x y) (b : Forward y x) : x = y := by
  obtain ⟨i,j,xi,yj,lt⟩ := a
  obtain ⟨j',i',yj',xi',gt⟩ := b
  cases Option.some.inj (xi.symm.trans xi')
  cases Option.some.inj (yj.symm.trans yj')
  cases ArraySort.antisymm lt gt
  exact injective xi yj

theorem agree {xs ys} (same : List.Perm xs ys)
    (a : xs.Pairwise Forward) (b : ys.Pairwise Forward) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact same.symm.eq_nil.symm
  | cons x xs ih =>
    cases ys with
    | nil => cases same.eq_nil
    | cons y ys =>
      obtain ⟨low,tail⟩ := List.pairwise_cons.mp a
      obtain ⟨first,rest⟩ := List.pairwise_cons.mp b
      have eq : x = y := by
        rcases List.mem_cons.mp (same.mem_iff.mp (.head _)) with xy | belongs
        · exact xy
        rcases List.mem_cons.mp (same.mem_iff.mpr (.head _)) with yx | present
        · exact yx.symm
        exact (low _ present).agree (first _ belongs)
      subst y
      exact congrArg (List.cons x) (ih same.cons_inv tail rest)

theorem value_at {v : V} {xs : List Entry} (hit : v ∈ xs.map Entry.value) :
    ∃ x ∈ xs, x.value = v := by
  induction xs with
  | nil => cases hit
  | cons a xs ih =>
    cases hit with
    | head => exact ⟨a,.head _,rfl⟩
    | tail _ later =>
      obtain ⟨x,mem,eq⟩ := ih later
      exact ⟨x,.tail _ mem,eq⟩

theorem forward {xs ys} (run : Ordered byText xs ys) : ys.Pairwise Forward := by
  obtain ⟨is,js,input,sorted,rfl⟩ := run
  have all : ∀ j ∈ js, byText j.value = some j.key :=
    fun j hit => ((decorated input).2.2 j (sorted.1.mem_iff.mp hit)).2
  have prior := sorted.2
  clear input sorted
  induction js with
  | nil => exact .nil
  | cons j js ih =>
    have parts := List.pairwise_cons.mp prior
    refine .cons ?_ (ih (fun x h => all x (.tail _ h)) parts.2)
    intro v hit
    obtain ⟨x,member,rfl⟩ := value_at hit
    exact ⟨_,_,all j (.head _),all x (.tail _ member),(parts.1 x member).1⟩

theorem ready {xs : List V} (ok : ∀ x ∈ xs, ∃ k, byText x = some k) (n : Nat) :
    ∃ es, decorate byText n xs = some es := by
  induction xs generalizing n with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨k,hk⟩ := ok x (.head _)
    obtain ⟨rest,tail⟩ := ih (fun y hit => ok y (.tail _ hit)) (n+1)
    rw [decorate,hk,tail]
    exact ⟨_,rfl⟩

-- Every initial ordering of the same key multiset has the same observable
-- values after the stable sort. Equal keys retain their occurrence order.
theorem independent {xs ys zs} (ok : Ordered byText xs zs) (reorder : List.Perm ys xs) :
    Ordered byText ys zs := by
  have all : ∀ x ∈ ys, ∃ k, byText x = some k := by
    intro x hit
    obtain ⟨is,js,input,_,_⟩ := ok
    have names := decorated input
    have p := reorder.mem_iff.mp hit
    rw [← names.1] at p
    obtain ⟨j,mem,rfl⟩ := value_at p
    exact ⟨_,(names.2.2 _ mem).2⟩
  obtain ⟨es,read⟩ := ready all 0
  have done : Ordered byText ys ((order es).map Entry.value) :=
    ⟨es,order es,read,ordered (decorated read).2.1,rfl⟩
  rw [← agree ((done.perm.trans reorder).trans ok.perm.symm) (forward done) (forward ok)]
  exact done

end JsProof.Test262.SmTypedOwn
