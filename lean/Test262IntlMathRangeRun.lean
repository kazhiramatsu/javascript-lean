import Test262IntlMathRangeCheck

/-!
Each range call starts with the heap left by the preceding assertion. A parts-producing call allocates a new array before the next row. No ordering premise is present.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlMathRange
open Values Objects


open Intl.MathRange
open Intl.Relative (Memory)
open IntlRangeErrors (Setup)
open Intl.Options (ascii)
open IntlLocaleRange (codec)

structure Call (m : Method) (ops : Strings.Ops Unit) (data : Data) (r : Row) (h t : Memory) : Prop where
  observation : ∃ p,
    Accept m h r p ∧
    run m (service m).slots ops IntlRangeErrors.Scene.rangeId h
      (.object (service m).receiver) (value r.left) (value r.right) (continuation data m) =
      some (display data m p h) ∧
    t = (display data m p h).2 ∧
    Typed h (display data m p h) (expected m) ∧ r.expected = ascii (expected m)

inductive Ran (m : Method) (ops : Strings.Ops Unit) (data : Data) :
    List Row → Memory → Memory → Prop where
  | done : Ran m ops data [] h h
  | step : Call m ops data r h t → Ran m ops data rs t u → Ran m ops data (r::rs) h u

theorem runs {m : Method} {rows : List Row} (ok : rows.all (check m) = true)
    (ops : Strings.Ops Unit) (same : ops.codec = codec) (data : Data) (h) :
    ∃ t, Ran m ops data rows h t := by
  induction rows generalizing h with
  | nil => exact ⟨_,.done⟩
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨msg,p,entered⟩ := valid h ok.1
    have exactRun := (entered ops same).displayed IntlRangeErrors.Scene.rangeId data
    obtain ⟨u,rest⟩ := ih ok.2 (display data m p h).2
    exact ⟨u,.step ⟨p,entered,exactRun.1,rfl,exactRun.2,msg⟩ rest⟩

structure Passed (p : Program) : Prop where
  receiver : Setup.Prepared (service p.method)
  populated : p.rows.isEmpty = false
  sequence : ∀ (ops : Strings.Ops Unit), ops.codec = codec →
    ∀ data, ∃ t, Ran p.method ops data p.rows (service p.method).start t

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨Setup.prepared _,ok.1,fun ops eq data => runs ok.2 ops eq data _⟩

end JsProof.Test262.IntlMathRange
