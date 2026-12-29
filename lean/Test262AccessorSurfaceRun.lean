import Test262AccessorSurfaceMetadata

set_option backward.match.sparseCases false
namespace JsProof.Test262.AccessorSurface
open Objects
open Values (Datum)
open Assignments (ascii)

inductive Program where
  | metadata (s : Slot) (field : Field) (value : Datum) (w e c : Bool)
  | direct (s : Slot) (w e c : Bool)
  | inspect (s : Slot) (write : Bool) (setter getterType : Datum) (e c : Bool)
  deriving Repr, Lean.ToExpr

def Program.slot : Program → Slot
  | .metadata s .. | .direct s .. | .inspect s .. => s

def check : Program → Bool
  | .metadata s field value w e c =>
    Properties.same (.primitive value) ((field.site s).original 2) &&
      decide (w = false ∧ e = false ∧ c = true)
  | .direct s w e c =>
    decide (s = .toPrimitive ∧ w = false ∧ e = false ∧ c = true)
  | .inspect s write setter getterType e c =>
    decide (s.getter = true ∧ (write = true → s.species = true) ∧ e = false ∧ c = true) &&
      Harness.same setter .undef && Harness.same getterType (.text (ascii "function"))

def Verified (p : Program) : Prop :=
  lookup p.slot.path p.slot.key = some p.slot ∧ match p with
  | .metadata s field value w e c =>
    Objects.Value.primitive value = (field.site s).original 2 ∧
    w = false ∧ e = false ∧ c = true ∧ Tested s field
  | .direct s w e c =>
    s.desc = .data (.object 2) w e c ∧
      ∀ call, ∃ t, Properties.Probed call (initial s) 1 s.key (.object 2) trial w t
  | .inspect s write setter getterType e c =>
    s.desc = .accessor (some 2) none e c ∧ setter = .undef ∧
      getterType = .text (ascii "function") ∧ Observed s write

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  refine ⟨resolved _,?_⟩
  cases p with
  | metadata s field value w e c =>
    rw [check,Bool.and_eq_true,Properties.same_iff,decide_eq_true_eq] at ok
    obtain ⟨v,rfl,rfl,rfl⟩ := ok
    exact ⟨v,rfl,rfl,rfl,metadata s field⟩
  | direct s w e c =>
    rw [check,decide_eq_true_eq] at ok
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ok
    exact ⟨ordinary_symbol,date_method⟩
  | inspect s write setter getterType e c =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      Harness.same_iff,Harness.same_iff] at ok
    obtain ⟨⟨⟨g,allowed,rfl,rfl⟩,absent⟩,ty⟩ := ok
    exact ⟨accessor g,absent,ty,observe g allowed⟩

end JsProof.Test262.AccessorSurface
