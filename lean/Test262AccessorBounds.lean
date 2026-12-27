import Test262AccessorNames
import NumberOrder

/-! Lower inclusive numeric bounds into existing conditional callback
operations. A pure identifier read is stable. The first comparison is
restricted to numbers and rejects NaN before testing the complement. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.AccessorScripts
open Objects Values CallbackScripts

def bound (lower : Bool) (id : String) (n : Nat) : CallbackScripts.Formula :=
  ⟨⟨false,.binary (.numericEq false) (.name id) (.name id)⟩,
    some (true,⟨true,.binary (if lower then .lt else .gt)
      (.name id) (.scalar (.constant (.whole false n)))⟩)⟩

theorem lower_exact (x : Number) (n : Nat) :
    (x.strictEqual x && !x.lt (.ofNat n)) = x.ge (.ofNat n) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,Number.strictEqual_self,Bool.not_eq_true',← Bool.not_eq_true,Number.ge]
  exact ⟨fun ⟨valid,order⟩ => (Number.le_complement (Number.natural_not_nan _) valid).mpr order,
    fun ok => ⟨((Number.le_iff _ _).mp ok).2.1,
      (Number.le_complement (Number.natural_not_nan _) ((Number.le_iff _ _).mp ok).2.1).mp ok⟩⟩

theorem upper_exact (x : Number) (n : Nat) :
    (x.strictEqual x && !x.gt (.ofNat n)) = x.le (.ofNat n) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,Number.strictEqual_self,Bool.not_eq_true',← Bool.not_eq_true,Number.gt]
  exact ⟨fun ⟨valid,order⟩ => (Number.le_complement valid (Number.natural_not_nan _)).mpr order,
    fun ok => ⟨((Number.le_iff _ _).mp ok).1,
      (Number.le_complement ((Number.le_iff _ _).mp ok).1 (Number.natural_not_nan _)).mp ok⟩⟩

theorem bound_exact {f : CallbackScripts.Frame} {h : CallbackScripts.Realm}
    {id : String} {x : Number} (known : f.lookup h id = some (.primitive (.number x)))
    (lower : Bool) (n : Nat) :
    (bound lower id n).eval f h =
      some (ArrayCallback.boolean (if lower then x.ge (.ofNat n) else x.le (.ofNat n)),h) := by
  have lookup : (Operand.name id).eval f h = some (.primitive (.number x),h) := by
    rw [Operand.eval,known]; rfl
  have guardEq : (Part.mk false (.binary (.numericEq false) (.name id) (.name id))).eval f h =
      some (ArrayCallback.boolean (x.strictEqual x),h) := by
    rw [Part.eval,CallbackScripts.Test.eval,lookup]
    dsimp only [Bind.bind,Option.bind]
    rw [lookup]
    change some (ArrayCallback.boolean (x.strictEqual x != false),h) = _
    cases x.strictEqual x <;> rfl
  have upper : (Part.mk true (.binary .gt (.name id) (.scalar (.constant (.whole false n))))).eval f h =
      some (ArrayCallback.boolean (!x.gt (.ofNat n)),h) := by
    rw [Part.eval,CallbackScripts.Test.eval,lookup]; rfl
  have bottom : (Part.mk true (.binary .lt (.name id) (.scalar (.constant (.whole false n))))).eval f h =
      some (ArrayCallback.boolean (!x.lt (.ofNat n)),h) := by
    rw [Part.eval,CallbackScripts.Test.eval,lookup]; rfl
  cases lower with
  | false =>
    rw [bound,CallbackScripts.Formula.eval,guardEq]; change _ = some (ArrayCallback.boolean (x.le (.ofNat n)),h); rw [← upper_exact]
    cases x.strictEqual x
    · rfl
    · exact upper
  | true =>
    rw [bound,CallbackScripts.Formula.eval,guardEq]; change _ = some (ArrayCallback.boolean (x.ge (.ofNat n)),h); rw [← lower_exact]
    cases x.strictEqual x
    · rfl
    · exact bottom

theorem typeof_undef (h : CallbackScripts.Realm) (x : Objects.Value) :
    (typeName h x == "undefined") = ArrayScripts.same false x .undef := by
  apply Bool.eq_iff_iff.mpr
  rw [ArrayScripts.same_iff]
  change _ ↔ x = .undef
  cases x with
  | primitive d =>
    cases d <;> first
      | exact ⟨fun _ => rfl,fun _ => rfl⟩
      | exact ⟨fun no => (by change false = true at no; cases no),fun no => (by cases no)⟩
  | symbol => exact ⟨fun no => (by change false = true at no; cases no),fun no => (by cases no)⟩
  | object i =>
    rw [typeName]
    split <;> exact ⟨fun no => (by change false = true at no; cases no),fun no => (by cases no)⟩


theorem strict_undef (h : CallbackScripts.Realm) (x : Objects.Value) :
    (typeName h x == "undefined") = ArrayScripts.strict x .undef := by
  rw [typeof_undef]
  cases x with
  | primitive d =>
    have numeric : ArrayScripts.strict (.primitive d) .undef = decide (d = Datum.undef) := by
      cases d <;> rfl
    apply Bool.eq_iff_iff.mpr
    rw [ArrayScripts.same_iff,numeric,decide_eq_true_eq]
    exact ⟨Objects.Value.primitive.inj,fun eq => congrArg Objects.Value.primitive eq⟩
  | _ => rfl

theorem bound_iff {f : CallbackScripts.Frame} {h : CallbackScripts.Realm}
    {id : String} {lower : Bool} {n : Nat} {out : Objects.Value × CallbackScripts.Realm} :
    (bound lower id n).eval f h = some out ↔
      ∃ x, f.lookup h id = some (.primitive (.number x)) ∧
        out = (ArrayCallback.boolean (if lower then x.ge (.ofNat n) else x.le (.ofNat n)),h) := by
  constructor
  · intro done
    have first := done
    rw [bound,CallbackScripts.Formula.eval] at first
    obtain ⟨_,part,_⟩ := Assign.bind_some_iff.mp first
    rw [Part.eval] at part
    obtain ⟨_,test,_⟩ := Assign.bind_some_iff.mp part
    rw [CallbackScripts.Test.eval] at test
    obtain ⟨⟨value,heap⟩,seen,rest⟩ := Assign.bind_some_iff.mp test
    obtain ⟨⟨_,_⟩,_,last⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,check,_⟩ := Assign.bind_some_iff.mp last
    rw [Operand.eval] at seen
    obtain ⟨_,known,result⟩ := Assign.bind_some_iff.mp seen
    cases result
    cases value with
    | primitive d =>
      cases d with
      | number x => exact ⟨x,known,Option.some.inj (done.symm.trans (bound_exact known lower n))⟩
      | _ => cases check
    | _ => cases check
  · rintro ⟨x,known,rfl⟩
    exact bound_exact known lower n

end JsProof.Test262.AccessorScripts
