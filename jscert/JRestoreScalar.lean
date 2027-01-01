import JEraseCases

/-! Recover typed witnesses from the actual slot checks in JConcrete.
The missing UTF-16 bound is explicit. The old comparison against the
string tag does not constrain the natural numbers in a code-unit list. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure


/-- Exactly the binder of the old model for every parser input. -/
abbrev Slot (s : String) := {x : T // sortOK s x = true}

theorem sameSlot (cfg : Input) (s : String) : Slot s = B (model cfg) s := rfl

theorem ok {s : String} (v : Slot s) : v.val.ok = true := by
  cases h : v.val.ok with
  | false => have bad := v.property; simp [sortOK,h] at bad
  | true => rfl

def UTF16 (x : T) : Prop := ∀ u, x = units u → ∀ n ∈ u, n < 65536

theorem textType (x : T) (k : x.ty = "string") (bounded : UTF16 x) :
    Has .t_string x := by
  cases x with
  | val a =>
    cases a with
    | primitive d =>
      cases d with
      | text u => exact .utf16 u (bounded u rfl)
      | _ => simp [T.ty] at k
    | _ => simp [T.ty] at k
  | _ => simp [T.ty] at k

theorem boolType (x : T) (k : x.ty = "bool") : Has .t_bool x := by
  cases x with
  | val a =>
    cases a with
    | primitive d =>
      cases d with
      | flag b =>
        cases b
        · exact F.false_0.property
        · exact F.true_0.property
      | _ => simp [T.ty] at k
    | _ => simp [T.ty] at k
  | _ => simp [T.ty] at k

theorem numberType (x : T) (k : x.ty = "number") : Has .t_number x := by
  cases x with
  | val a =>
    cases a with
    | primitive d =>
      cases d with
      | number n => exact .number n
      | _ => simp [T.ty] at k
    | _ => simp [T.ty] at k
  | _ => simp [T.ty] at k

theorem objectType (x : T) (k : x.ty = "object") : Has .t_object_loc x := by
  cases x with
  | val a =>
    cases a with
    | object i => exact .objectId i
    | primitive d => cases d <;> simp [T.ty] at k
    | _ => simp [T.ty] at k
  | _ => simp [T.ty] at k

theorem raw_payload {x : T} (h : x.ok = true) (named : x.ty ≠ "") : Payload x := by
  refine ⟨h,?_,?_⟩
  · cases x with
    | val _ => exact (by decide : "" ≠ "res")
    | _ => exact False.elim (named rfl)
  · intro j e
    rw [e] at named
    exact named rfl

theorem asPrimitive (x : T) (h : x.ok = true) (kind : x.ty ≠ "") (basic : x.ty ≠ "object")
    (bounded : UTF16 x) : Has .t_prim x := by
  have p := raw_payload h kind
  have c : x.ty = "undef" ∨ x.ty = "null" ∨ x.ty = "bool" ∨ x.ty = "number" ∨ x.ty = "string" := by
    cases x with
    | val a =>
      cases a with
      | primitive d => cases d <;> simp [T.ty] at kind ⊢
      | _ => simp [T.ty] at kind basic
    | _ => exact False.elim (kind rfl)
  rcases c with u|u|u|u|u
  · cases x with
    | val a =>
      cases a with
      | primitive d =>
        cases d with
        | undef => exact F.undef_0.property
        | _ => simp [T.ty] at u
      | _ => simp [T.ty] at u
    | _ => simp [T.ty] at u
  · cases x with
    | val a =>
      cases a with
      | primitive d =>
        cases d with
        | null => exact F.null_0.property
        | _ => simp [T.ty] at u
      | _ => simp [T.ty] at u
    | _ => simp [T.ty] at u
  · exact p.prim_bool ▸ (F.prim_bool_1 ⟨x,boolType x u⟩).property
  · exact p.prim_number ▸ (F.prim_number_1 ⟨x,numberType x u⟩).property
  · exact p.prim_string ▸ (F.prim_string_1 ⟨x,textType x u bounded⟩).property

theorem asValue (x : T) (h : x.ok = true) (kind : x.ty ≠ "") (bounded : UTF16 x) :
    Has .t_value x := by
  have p := raw_payload h kind
  by_cases obj : x.ty = "object"
  · exact p.value_object ▸ (F.value_object_1 ⟨x,objectType x obj⟩).property
  · exact p.value_prim ▸ (F.value_prim_1 ⟨x,asPrimitive x h kind obj bounded⟩).property

theorem integer (v : Slot "int") : Has .t_int v.val := by
  have h := v.property
  simp (disch := decide) only [sortOK,misses,ok v] at h
  rcases v with ⟨x,_⟩
  cases x with
  | z i => exact .integer i
  | _ => exact False.elim (Bool.false_ne_true h)

theorem env (v : Slot "env_loc") : Has .t_env_loc v.val := by
  have h := v.property
  simp (disch := decide) only [sortOK,misses,ok v] at h
  rcases v with ⟨x,_⟩
  cases x with
  | z i =>
    cases i with
    | ofNat n => exact .envId n
    | negSucc n =>
      have bad : decide (Int.negSucc n ≥ 0) = true := h
      have := of_decide_eq_true bad
      omega
  | _ => exact False.elim (Bool.false_ne_true h)

theorem provided (v : Slot "prealloc") : Has .t_prealloc v.val := by
  have h := v.property
  simp (disch := decide) only [sortOK,misses,ok v] at h
  rcases v with ⟨x,_⟩
  cases x with
  | val a =>
    cases a with
    | object i => exact .allocated i (of_decide_eq_true h)
    | _ => exact False.elim (Bool.false_ne_true h)
  | _ => exact False.elim (Bool.false_ne_true h)

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.sameSlot
#print axioms JsProof.JSCert.Restore.ok
#print axioms JsProof.JSCert.Restore.textType
#print axioms JsProof.JSCert.Restore.boolType
#print axioms JsProof.JSCert.Restore.numberType
#print axioms JsProof.JSCert.Restore.objectType
#print axioms JsProof.JSCert.Restore.raw_payload
#print axioms JsProof.JSCert.Restore.asPrimitive
#print axioms JsProof.JSCert.Restore.asValue
#print axioms JsProof.JSCert.Restore.integer
#print axioms JsProof.JSCert.Restore.env
#print axioms JsProof.JSCert.Restore.provided
