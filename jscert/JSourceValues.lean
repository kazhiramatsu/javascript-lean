import JSourceLocations
import JSourceDeclared
import JRestoreScalar

/-! A source value uses an abstract numeric carrier and a byte alphabet.
An encoding is faithful on that carrier. For example, one may choose a
canonical representative per JS Number. A many-to-one interpretation of
all NaN payloads does not satisfy this condition. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Values Typed

structure Encoding (N : Type) where
  number : N → Number
  injective : ∀ {x y}, number x = number y → x = y

/-- The source tests equality against three distinguished constants. -/
structure Constants {N : Type} (ext : External N) (rep : Encoding N) : Prop where
  nan : rep.number ext.nan = Number.nan
  zero : rep.number ext.zero = Number.posZero
  neg_zero : rep.number ext.neg_zero = Number.negZero

def widen (s : Bytes) : List Nat := s.map Fin.val

theorem widenValid (s : Bytes) : Text.Valid (widen s) := by
  intro n h
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
  exact Nat.lt_trans u.isLt (by decide)

theorem widenInjective {a b : Bytes} (eq : widen a = widen b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [widen] at eq ⊢
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨h,t⟩ := List.cons.inj eq
      rw [Fin.ext h,ih t]

variable {N : Type}

def datum (rep : Encoding N) : Prim N → Datum
  | .prim_null => .null
  | .prim_undef => .undef
  | .prim_bool b => .flag b
  | .prim_number n => .number (rep.number n)
  | .prim_string s => .text (widen s)

def rawPrim (rep : Encoding N) (p : Prim N) : T := .val (.primitive (datum rep p))

def rawVal (rep : Encoding N) : Val N → T
  | .value_prim p => rawPrim rep p
  | .value_object l => loc (address l)

theorem datumInjective (rep : Encoding N) {a b : Prim N}
    (h : datum rep a = datum rep b) : a = b := by
  cases a <;> cases b <;> simp [datum] at h ⊢
  · exact h
  · exact rep.injective h
  · exact widenInjective h

theorem rawInjective (rep : Encoding N) {a b : Val N}
    (same : rawVal rep a = rawVal rep b) : a = b := by
  cases a <;> cases b <;> simp [rawVal,rawPrim,loc] at same ⊢
  · exact datumInjective rep same
  · exact addressInjective same

theorem rawSame (rep : Encoding N) {a b : Val N} :
    (rawVal rep a == rawVal rep b) = true ↔ a = b := by
  rw [T.beq_iff]
  exact ⟨rawInjective rep,congrArg _⟩

theorem rawValid (rep : Encoding N) (v : Val N) : Restore.UTF16 (rawVal rep v) := by
  intro u eq
  cases v with
  | value_object => simp [rawVal,units,loc] at eq
  | value_prim p =>
    cases p <;> simp [rawVal,rawPrim,datum,units] at eq
    exact eq ▸ widenValid _

theorem rawClean (rep : Encoding N) (v : Val N) : (rawVal rep v).ok = true := by
  cases v <;> simp [rawVal,rawPrim,loc,T.ok]

theorem rawKind (rep : Encoding N) (v : Val N) : (rawVal rep v).ty ≠ "" := by
  cases v with
  | value_object => exact (by decide : "object" ≠ "")
  | value_prim p => cases p <;> simp [rawVal,rawPrim,datum,T.ty]

def asPrim (rep : Encoding N) (p : Prim N) : E .t_prim :=
  ⟨rawPrim rep p, Restore.asPrimitive _ (rawClean rep (.value_prim p))
    (rawKind rep (.value_prim p))
    (by cases p <;> simp [rawPrim,datum,T.ty]) (rawValid rep (.value_prim p))⟩

def asVal (rep : Encoding N) (v : Val N) : E .t_value :=
  ⟨rawVal rep v, Restore.asValue _ (rawClean rep v) (rawKind rep v) (rawValid rep v)⟩

theorem typedPrimitive (rep : Encoding N) (p : Prim N) :
    F.value_prim_1 (asPrim rep p) = asVal rep (.value_prim p) :=
  Subtype.ext (Erasure.payload_literal (datum rep p)).value_prim

theorem typedObject (rep : Encoding N) (l : Location) :
    F.value_object_1 ⟨loc (address l),.objectId _⟩ = asVal rep (.value_object l) := by
  have h := Restore.raw_payload (rawClean rep (.value_object l)) (rawKind rep (.value_object l))
  exact Subtype.ext h.value_object

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.widenValid
#print axioms JsProof.JSCert.Source.widenInjective
#print axioms JsProof.JSCert.Source.datumInjective
#print axioms JsProof.JSCert.Source.rawInjective
#print axioms JsProof.JSCert.Source.rawSame
#print axioms JsProof.JSCert.Source.rawValid
#print axioms JsProof.JSCert.Source.rawClean
#print axioms JsProof.JSCert.Source.rawKind
#print axioms JsProof.JSCert.Source.typedPrimitive
#print axioms JsProof.JSCert.Source.typedObject
