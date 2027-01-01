import JSourceStringConcrete
import JSourceStringModelPass

/-! Join an observation from the ordinary Test262 heap to a complete
own-property derivation. Inherited misses have passed both prototypes.
A fresh ordinary field gets its own branch and is never reinterpreted
as a missing exotic index. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)

variable {p : Setup} {s : Text} {i : Nat} {v : Datum}
  {d : Option Descriptor} {q : Subscript} {name : Text} {w e c : Bool}

inductive ByteIndex.Yields : Option Descriptor → Datum → Prop where
  | absent : ByteIndex.Yields none .undef
  | unit (u : Nat) : ByteIndex.Yields (some (StringIndex.data u)) (.text [u])

/-- Both heaps are named. The same descriptor occurs on the Test262
object and in both Lean JSCert replies. Their other fields can differ. -/
structure ByteIndex.Matched (p : Setup) (i : Nat) (v : Datum) (d : Option Descriptor) : Prop where
  value : ByteIndex.Yields d v
  observed : ∃ o, p.after.node freshId = some o ∧ o.own (Assign.indexKey i) = d
  projected : ∀ b : Bytes, widen b = p.text → (ByteIndex.projected b i).means d
  valid : Text.Valid p.text
  allocated : (F.object_alloc_2 F.state_initial_0 (ByteIndex.boxed p.text valid)).val =
    pair (ByteIndex.location p.text valid).val (ByteIndex.state p.text valid).val
  paired : ∀ cfg cx, ByteIndex.Returns cfg cx
    (ByteIndex.state p.text valid) (ByteIndex.location p.text valid) i d

theorem ByteIndex.Yields.deterministic {other : Datum}
    (a : ByteIndex.Yields d v) (b : ByteIndex.Yields d other) : v = other := by
  cases a <;> cases b <;> rfl

theorem ByteIndex.match_results (value : ByteIndex.Yields d v)
    (own : ∃ o, p.after.node freshId = some o ∧ o.own (Assign.indexKey i) = d)
    (bridge : ByteIndex.Corresponds p.text i d) (arith : ByteIndex.Arithmetic i) :
    ByteIndex.Matched p i v d :=
  ⟨value,own,bridge.bytes,bridge.valid,ByteIndex.allocated _ _,
    fun cfg cx => (bridge.allocated_lookup arith cfg cx).2⟩

theorem ByteIndex.Indexed.full (index : ByteIndex.Indexed p i v)
    (arith : ByteIndex.Arithmetic i) :
    ByteIndex.Matched p i v (StringIndex.property p.text (Assign.indexKey i)) := by
  have small := ByteIndex.small arith
  have rank : i < Arrays.maxLength := by unfold Arrays.maxLength; omega
  refine ByteIndex.match_results ?_ index.descriptor (index.guarded small) arith
  rw [index.expected,ByteIndex.element]
  split
  next hit =>
    rw [indexUnit _ rank hit]
    exact .unit _
  next outside =>
    rw [indexAbsent _ rank (Nat.le_of_not_lt outside)]
    exact .absent

theorem ByteIndex.Indexed.digit (index : ByteIndex.Indexed p i v) (one : i < 10) :
    ByteIndex.Matched p i v (StringIndex.property p.text (Assign.indexKey i)) :=
  index.full (ByteIndex.single_digit one)

theorem ByteIndex.checked_read (checked : ByteIndex.Checked p (.same q v)) :
    ∃ k, Resolves q k ∧ ByteIndex.ReadAt p k v ∧
      ∀ j, Key.string k = Assign.indexKey j → ByteIndex.Arithmetic j →
        ByteIndex.Matched p j v (StringIndex.property p.text (Assign.indexKey j)) ∨
          ByteIndex.Ordinary p j v := by
  obtain ⟨k,resolves,got,tested⟩ := checked
  refine ⟨k,resolves,got,fun j canonical arith => ?_⟩
  have small := ByteIndex.small arith
  cases tested j (by unfold Arrays.maxLength; omega) canonical with
  | inl index => exact .inl (index.full arith)
  | inr field => exact .inr field

theorem ByteIndex.checked_verify (checked : ByteIndex.Checked p (.verify name w e c)) :
    w = false ∧ e = true ∧ c = false ∧
    ∃ j u, Key.string name = Assign.indexKey j ∧ j < p.text.length ∧ Probed p.text name u ∧
      (ByteIndex.Arithmetic j → ByteIndex.Matched p j (.text [u]) (some (StringIndex.data u))) := by
  obtain ⟨_,after,hw,he,hc,u,seen,j,key,inside,bridge⟩ := checked
  refine ⟨hw,he,hc,j,u,key,inside,seen,fun arith =>
    ByteIndex.match_results (.unit u) ?_ (bridge (ByteIndex.small arith)) arith⟩
  rw [after,← key]
  exact ⟨_,JsProof.Test262.BoxedBrand.cell _ _,seen.found⟩

/-- Conversely, a different result cannot pass as a compatible
observation of the same heap and index. -/
theorem ByteIndex.Matched.unique {v' : Datum} {d' : Option Descriptor}
    (a : ByteIndex.Matched p i v d) (b : ByteIndex.Matched p i v' d') :
    v = v' ∧ d = d' := by
  obtain ⟨x,ha,da⟩ := a.observed
  obtain ⟨y,hb,db⟩ := b.observed
  have eq := Option.some.inj (ha.symm.trans hb)
  subst y
  have hd := da.symm.trans db
  have other : ByteIndex.Yields d v' := hd.symm ▸ b.value
  exact ⟨a.value.deterministic other,hd⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ByteIndex.Yields.deterministic
#print axioms JsProof.JSCert.Source.ByteIndex.match_results
#print axioms JsProof.JSCert.Source.ByteIndex.Indexed.full
#print axioms JsProof.JSCert.Source.ByteIndex.Indexed.digit
#print axioms JsProof.JSCert.Source.ByteIndex.checked_read
#print axioms JsProof.JSCert.Source.ByteIndex.checked_verify
#print axioms JsProof.JSCert.Source.ByteIndex.Matched.unique
