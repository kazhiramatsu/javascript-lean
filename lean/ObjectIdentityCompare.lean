import ObjectBoxingLaws

/-! The Value representation canonicalizes all Number NaN encodings
and distinguishes its two zeroes. For Object.is there is no coercion,
property access or recursive comparison of heap contents. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Identity
open Values (Number Binary64)

def same (x y : Value) := decide (x = y)

theorem same_iff (x y : Value) : same x y = true ↔ x = y := decide_eq_true_eq.to_iff

theorem numeric (x y : Number) :
    same (.primitive (.number x)) (.primitive (.number y)) = true ↔ x.sameValue y = true := by
  rw [same_iff,Value.primitive.injEq,Values.Datum.number.injEq,Number.sameValue_iff]

theorem encoded (x y : Binary64) :
    same (.primitive (.number (.ofBits x))) (.primitive (.number (.ofBits y))) = true ↔
      x = y ∨ (Binary64.exponent x = 2047 ∧ Binary64.fraction x ≠ 0) ∧
        (Binary64.exponent y = 2047 ∧ Binary64.fraction y ≠ 0) :=
  (numeric _ _).trans (Number.same_encoding x y)

theorem zeros :
    same (.primitive (.number .posZero)) (.primitive (.number .negZero)) = false := rfl

theorem references (x y : ObjectId) : same (.object x) (.object y) = true ↔ x = y := by
  rw [same_iff,Value.object.injEq]

theorem symbols (x y : SymbolId) : same (.symbol x) (.symbol y) = true ↔ x = y := by
  rw [same_iff,Value.symbol.injEq]

theorem symbol_not_object (x : SymbolId) (y : ObjectId) :
    same (.symbol x) (.object y) = false := rfl

variable {S : Type}

theorem object_input (r : Boxing.Realm S) (h : Heap S) (i : ObjectId) :
    Boxing.Executes r h .call (.object i) ⟨.normal i,h,[]⟩ ∧
    Boxing.Executes r h .construct (.object i) ⟨.normal i,h,[]⟩ ∧
    same (.object i) (.object i) = true :=
  ⟨Boxing.run_iff.mp (Boxing.direct_object r h i).1,
    Boxing.run_iff.mp (Boxing.direct_object r h i).2.1,(references i i).mpr rfl⟩

theorem separate (r : Boxing.Realm S) (h : Heap S) {v : Value} (ok : Boxing.Boxable v)
    (left right : Boxing.Mode) (a : Boxing.Standard left) (b : Boxing.Standard right) :
    ∃ i t j u, Boxing.Executes r h left v ⟨.normal i,t,[.box v (.normal i)]⟩ ∧
      Boxing.Executes r t right v ⟨.normal j,u,[.box v (.normal j)]⟩ ∧
      same (.object i) (.object j) = false := by
  obtain ⟨i,t,j,u,one,two,ne⟩ := Boxing.wrapped_distinct r h ok left right a b
  refine ⟨i,t,j,u,Boxing.run_iff.mp one,Boxing.run_iff.mp two,?_⟩
  cases hit : same (.object i) (.object j) with
  | false => rfl
  | true => exact False.elim (ne ((references i j).mp hit))

end JsProof.Objects.Identity
