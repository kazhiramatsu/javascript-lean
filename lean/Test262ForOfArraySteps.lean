import Test262ForOfArrayNext

/-!
The step relation and executor agree on all projected objects. Each
loop assertion reads its specified operand and compares by SameValue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Sparse
theorem step_iff {m o i out} : step m o i = some out ↔ Pull m o i out := by
  refine ⟨?_,Pull.computes⟩
  intro h
  unfold step at h
  obtain ⟨⟨n,w⟩,len,h⟩ := GeneratorMeta.unpack h
  dsimp only at h
  split at h
  · rename_i inside
    cases how : m.key with
    | true => rw [how] at h; cases h; exact .key len inside how
    | false =>
      rw [how] at h
      cases hit : Objects.get calls (realm o) 0 (Objects.Assign.indexKey i) receiver 3 with
      | none => rw [hit] at h; cases h
      | some result =>
        rw [hit] at h
        cases h
        exact .element len inside how (Objects.get_iff.mpr hit)
  · rename_i done
    cases h
    exact .endOf len (Nat.le_of_not_gt done)

open Objects.Assign (indexKey lengthKey)

inductive Probe where
  | element | key | entry | size
  deriving Lean.ToExpr, DecidableEq

structure Compared where
  property : Probe
  left : Atom
  right : Atom
  deriving Lean.ToExpr, DecidableEq

def equal (property : Probe) (v : Atom) : Compared := ⟨property,v,v⟩

def observations (m : Method) (i : Nat) (v : Atom) : List Compared :=
  match m with
  | .direct | .iterator => [equal .element v]
  | .keys => [equal .element (number i)]
  | .entries => [equal .key (number i),equal .entry v,equal .size (number 2)]

/-- The two field reads and length read are on the fresh result pair.
The right-hand side uses the source array and a separate Get. -/
inductive Inspected (o : Objects.Object) (i : Nat) :
    Method → Result → List Compared → Prop
  | direct : Read o i (.normal v,realm o) →
      Inspected o i .direct (.value v) [equal .element v]
  | iterator : Read o i (.normal v,realm o) →
      Inspected o i .iterator (.value v) [equal .element v]
  | key : Inspected o i .keys (.value (number i)) [equal .element (number i)]
  | entry {p : Objects.Object} :
      p.own (indexKey 0) = some (.fresh (number i)) →
      p.own (indexKey 1) = some (.fresh v) → Read o i (.normal v,realm o) →
      p.own lengthKey = some (Objects.Arrays.lengthDesc 2 true) →
      Inspected o i .entries (.entry p)
        [equal .key (number i),equal .entry v,equal .size (number 2)]

theorem Inspected.equal_values {o i m result vs} (h : Inspected o i m result vs) :
    ∀ c ∈ vs, c.left = c.right := by
  intro c hc
  cases h <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  · cases hc; rfl
  · cases hc; rfl
  · cases hc; rfl
  · rcases hc with rfl|rfl|rfl <;> rfl

def elementAt (xs : Slots) (i : Nat) : Atom :=
  (Objects.Arrays.slot xs i).getD .undef

theorem literal_step {xs o i} (literal : Literal xs o) (inside : i < xs.length)
    (small : xs.length ≤ Objects.Arrays.maxLength) (m : Method) :
    Pull m o i (item m i (elementAt xs i),realm o) ∧
      Inspected o i m (item m i (elementAt xs i)) (observations m i (elementAt xs i)) := by
  have len := (Objects.Arrays.literal_length literal).1
  have read : Read o i (.normal (elementAt xs i),realm o) :=
    slot_read literal (Nat.lt_of_lt_of_le inside small) rfl
  cases m with
  | direct => exact ⟨.element len inside rfl read,.direct read⟩
  | iterator => exact ⟨.element len inside rfl read,.iterator read⟩
  | keys => exact ⟨.key len inside rfl,.key⟩
  | entries =>
    obtain ⟨k,v,n⟩ := pair_fields i (elementAt xs i)
    exact ⟨.element len inside rfl read,.entry k v read n⟩

end JsProof.Test262.ForOf.Sparse
