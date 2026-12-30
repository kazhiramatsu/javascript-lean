import Test262IntlDurationZeroRead
import Test262IntlDurationZeroContrast

/-!
A single synchronized loop yields three SameValue checks per source axis. Auto yields the empty string under the no-padding choice. Always compares a negative-zero receiver argument to a positive-zero helper argument, with no numeric-clock separator or exponent assumption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationZero
open Values Objects


open Intl.Duration Intl.Duration.Render
open Intl.Options (ascii)
open IntlDurationStyles (Success returned atOptions)
open IntlDurationPattern (Invoked)
open Intl.ResultTable (Readable)
open ArrayJoin.Dense (array)

structure Invocation (k : Axis) : Prop where
  key : ascii k.name ++ ascii "Display" = ascii (Styles.displayName k)
  signs : (number true).sameValue (number false) = false
  exact : ∀ sign, NumberOps.Exact (.number (number sign)) 0
  operands : ∀ sign, Formatted k sign
  automatic : Success .en (options k false) false (slots k false)
  skipped : ∀ sign, Intl.Duration.evaluate (entries k sign) = some ⟨Intl.Duration.order,.ok {}⟩ ∧
    ∀ e seps, render (Spec.parts e (Spec.build seps (slots k false) {})) = []
  always : Success .en (options k true) false (slots k true)
  expectedInput : Invoked false [(k,0)] ∧ IntlDurationPattern.data [(k,0)] = entries k false ∧
    IntlDurationPattern.direct [(k,0)] = {}
  publicFields : ∀ l n key, key ∈ Helper.names →
    Intl.ResultField.Visible (returned (options k true) (slots k true) l n)
      (atOptions (options k true)).nodes.length key ((slots k true).project key)
  equal : ∃ t, Helper.read (slots k true) = some t ∧ ∀ ld : Locale, ld.chosen = ascii "en" →
    Agrees ld (slots k true) t {} (expected k true)

theorem invocation (k : Axis) : Invocation k := by
  have init := setup k true
  refine ⟨computed k,different,zero,formatted k,setup k false,fun b => ⟨input k b,hidden k⟩,
    init,⟨positive k,ordinary k⟩,fun l n => ?_,?_⟩
  · exact Helper.readOnly _ (Heap.allocate_preserves (IntlDurationStyles.stable _).root _)
      (init.output l n).node
  · obtain ⟨t,seen,run⟩ := Render.agreed (helper k)
    refine ⟨t,seen,?_⟩
    intro ld same
    have host : Host ld (slots k true) t {} := by
      refine ⟨same,?_,?_⟩
      · intro yes;rw [noClock] at yes;cases yes
      · intro yes;rw [Helper.power] at yes;cases e : Helper.decimalRow t .seconds <;> rw [e] at yes <;> cases yes
    obtain ⟨p,steps⟩ := run ld host
    rw [← steps.spec,shown] at steps
    exact steps

def labels (xs : List Axis) := xs.map (fun k => Objects.Value.primitive (.text (ascii k.name)))

def verify (p : Program) := decide (p.units = Styles.ordered)

structure Passed (p : Program) : Prop where
  order : p.units = Styles.ordered
  each : ∀ k ∈ p.units, Invocation k
  count : p.units.length * 3 = 30
  enumerated : ∀ {h : Store} {i}, h.node i = some (array id (labels p.units)) →
    Readable h i (labels p.units)
  alternateData : Styles.resolve (IntlDurationStyles.object (options .years false)) true =
    some ⟨Intl.Options.names .duration,.ok alternate⟩ ∧
    ∀ e, render (Spec.parts e (Spec.build colon alternate {})) ≠ []

theorem verified {p} (ok : verify p = true) : Passed p := by
  have eq : p.units = Styles.ordered := of_decide_eq_true ok
  refine ⟨eq,fun k _ => invocation k,by rw [eq];rfl,?_,selected,contrast⟩
  intro h i node
  exact Iteration.Indexed.Literal.dense _ node (by rw [eq];decide)
end JsProof.Test262.IntlDurationZero
