import ObjectRegExpStrictReset

/-! RegExpExec obtains a method on an arbitrary object. A normal
return is accepted precisely for null or an object, independently of
whether the returned object is callable. The fallback runs the
intrinsic algorithm only on receivers carrying the matcher slot. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpExec
open Values (Text)

variable {S : Type} {h t u : Heap S} {ops : Ops S} {v f : Value} {s : Text} {i : ObjectId}

theorem accepted_iff (h : Heap S) (v : Value) (j : Option ObjectId) :
    accept v h = (.normal j,h) ↔ v = RegExpUnit.external j := by
  cases j <;> cases v with
  | primitive d => cases d <;> constructor <;> intro e <;> cases e <;> rfl
  | symbol | object => constructor <;> intro e <;> cases e <;> rfl

theorem user_result (found : Read ops h i execKey (.normal f,t))
    (yes : ops.strings.conversion.callable t f = true)
    (called : call ops i s f t = some (.normal v,u)) :
    Executes ops h i s (accept v u) :=
  .normal found (.user yes (.normal called rfl))

theorem object_result (found : Read ops h i execKey (.normal f,t))
    (yes : ops.strings.conversion.callable t f = true)
    (called : call ops i s f t = some (.normal (.object j),u)) :
    Executes ops h i s (.normal (some j),u) :=
  user_result found yes called

theorem invalid_result (found : Read ops h i execKey (.normal f,t))
    (yes : ops.strings.conversion.callable t f = true)
    (called : call ops i s f t = some (.normal v,u))
    (nonNull : v ≠ .primitive .null) (nonObject : ∀ j, v ≠ .object j) :
    Executes ops h i s (.typeError,u) := by
  have run := user_result found yes called
  rw [invalid nonNull nonObject] at run
  exact run

theorem no_matcher (found : Read ops h i execKey (.normal f,t))
    (no : ops.strings.conversion.callable t f = false) (unbranded : ops.branded t i = false)
    (s : Text) : Executes ops h i s (.typeError,t) :=
  .normal found (.unbranded no unbranded)

theorem use_matcher (found : Read ops h i execKey (.normal f,t))
    (no : ops.strings.conversion.callable t f = false) (branded : ops.branded t i = true)
    (performed : ops.builtin t i s = some out) : Executes ops h i s out :=
  .normal found (.builtin no branded performed)

theorem test_returned {lib : RegExpMatches.Ops S} (allowed : Strings.allowed s = true)
    (answer : Executes lib.exec h i s (.normal j,u)) :
    RegExpUnit.test lib.exec h (.object i) (.primitive (.text s)) =
      some (.normal j.isSome,u) :=
  RegExpUnit.test_iff.mpr (.normal (RegExpReset.text allowed lib h) (.normal answer rfl))

end JsProof.Objects.RegExpExec
