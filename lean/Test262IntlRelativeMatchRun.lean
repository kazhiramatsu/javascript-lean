import Test262IntlRelativeMatchRead
import Test262IntlRelativeMatchRows
import Test262IntlRelativeRejectRun

/-!
The original outer array is immutable. Bind each actual element in
iteration order and require the full comparison for every entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelativeMatch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntlRelative (Method Created Available available identities count)
open Intl.Options.Trials (materialized)

def check : Case → Bool
  | .unit xs => !xs.isEmpty && decide (xs.length ≤ Arrays.maxLength) && xs.all aliases
  | .numeric rows => !rows.isEmpty && decide (rows.length ≤ Arrays.maxLength) && rows.all converts

def Observed (m : Method) : Case → Prop
  | .unit xs =>
    xs.isEmpty = false ∧ (∀ sym, Intl.Options.Trials.Input sym (xs.map Intl.Relative.text)) ∧
    ∀ x ∈ xs, Alias m x
  | .numeric rows =>
    rows.isEmpty = false ∧ (∀ sym, Intl.Options.Trials.Input sym (identities 16 rows)) ∧
    ∀ x ∈ rows, Converted m x

theorem observed (m : Method) {c : Case} (ok : check c = true) : Observed m c := by
  cases c with
  | unit xs =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    refine ⟨ok.1.1,fun sym => materialized sym _ ?_,
      fun x mem => alias m ((Values.checked_all _ _).mp ok.2 x mem)⟩
    rw [List.length_map]; exact ok.1.2
  | numeric rows =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    refine ⟨ok.1.1,fun sym => materialized sym _ ?_,fun x mem =>
      row m ((Values.checked_all _ _).mp ok.2 x mem)⟩
    rw [count]; exact ok.1.2

def verify (p : Program) := check p.test

structure Passed (p : Program) : Prop where
  ctor : Created
  probe : Available p.probe
  calls : Observed p.invoked p.test

theorem verified {p} (ok : verify p = true) : Passed p :=
  ⟨IntlRelative.created,available p.probe,observed p.invoked ok⟩

end JsProof.Test262.IntlRelativeMatch
