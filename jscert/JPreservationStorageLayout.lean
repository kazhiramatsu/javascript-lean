import JPreservationShape

/-!
Partial primitive-valued operations. A malformed operand may fault. Even
then these projections never produce an internal integer at value type.
-/
namespace JsProof.JSCert.Typed.Invariant.Shape
open Concrete Total Window Storage
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

private theorem projected {k : String} {xs : List T}
    (r : route k xs.length = some (k,xs.length,"compute"))
    (ok : xs.all T.ok = true) : op {} k xs = (compute {} k xs).getD (.fault k) := by
  unfold route at r
  simp [op,ok,r]

theorem getter (x : T) (ok : [x].all T.ok = true) :
    Fixed (op {} "attributes_accessor_get" [x]) := by
  rw [projected r87 ok]
  cases x with
  | attr a =>
    cases a with
    | accessor g _ _ _ => change Fixed (acc g); cases g <;> rfl
    | data => rfl
  | _ => rfl

theorem setter (x : T) (ok : [x].all T.ok = true) :
    Fixed (op {} "attributes_accessor_set" [x]) := by
  rw [projected r92 ok]
  cases x with
  | attr a =>
    cases a with
    | accessor _ g _ _ => change Fixed (acc g); cases g <;> rfl
    | data => rfl
  | _ => rfl

theorem data_field (x : T) (ok : [x].all T.ok = true) :
    Fixed (op {} "attributes_data_value" [x]) := by
  rw [projected r103 ok]
  cases x with
  | attr a => cases a <;> rfl
  | _ => rfl

theorem descriptor_field (x : T) (ok : [x].all T.ok = true) :
    Valid (.opt .t_value) (op {} "descriptor_value" [x]) := by
  rw [projected r167 ok]
  intro _
  cases x with
  | fields a =>
    change Fixed ((opt T.val a.value).atN 0)
    cases a.value <;> rfl
  | _ => rfl

theorem allocated_env {s : T} (safe : SafeState s) (lex entry : T) :
    Valid (.pair (.seq .t_env_loc) .t_state) (allocEnv s lex entry) := by
  unfold allocEnv
  cases s.atN 2 with
  | z i =>
    intro l t eq
    obtain ⟨rfl,rfl⟩ := pair_args (T.node.inj eq).2
    exact ⟨irrelevant _ _ rfl,(safe.elsewhere (i := 2) (by decide) _).env _ _⟩
  | _ => exact fault _ _

set_option backward.match.sparseCases true in
theorem allocated_object {s o : T} (state : SafeState s) (obj : SafeObject o)
    (ok : [s,o].all T.ok = true) :
    Valid (.pair .t_object_loc .t_state) (op {} "object_alloc" [s,o]) := by
  rw [projected r323 ok]
  have use_heap : compute {} "object_alloc" [s,o] = heapOps "object_alloc" [s,o] := by
    change (heapOps "object_alloc" [s,o] <|> none) = _
    cases heapOps "object_alloc" [s,o] <;> rfl
  have allocate : heapOps "object_alloc" [s,o] = (do
      let .z i := s.atN 2 | none
      let l := loc (i.toNat + 65536)
      return pair l (store (s.replaceAt 2 (.z (i+1))) l o)) := rfl
  rw [use_heap,allocate]
  cases s.atN 2 with
  | z i =>
    intro l t eq
    obtain ⟨rfl,rfl⟩ := pair_args (T.node.inj eq).2
    exact ⟨True.intro,(state.elsewhere (i := 2) (by decide) _).store _ obj⟩
  | _ => exact fault _ _

end JsProof.JSCert.Typed.Invariant.Shape
