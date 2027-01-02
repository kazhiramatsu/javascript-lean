import FlowClassRegExpUnicodeErrorStep

/-! Compose assertions without resetting the heap. Each successful assertion
    leaves precisely two fresh objects and preserves every previous node. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeError.ErrorFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open RegExpInvalid (ops regexpName syntaxName syntaxPrototype)
open RegExpInvalid.ErrorFlow (call call_iff recognized literal_eq option_eq literal_effect option_effect)
open RegExpFault (Input)
open RegExpStrict (invalid)

def Trace (h : World) (xs : Program) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile row xs) h) (Flow.VM.start (.done ()) t)

theorem trace_iff {h xs t} (known : Extends h) : Trace h xs t ↔ Ran h xs t := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun all => by cases all; rfl⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩
      obtain ⟨valid,rfl⟩ := (row_iff known).mp one
      exact .cons valid ((ih (preserved known)).mp tail)
    intro run
    cases run with
    | cons first rest =>
      exact ⟨_,(row_iff known).mpr ⟨first,rfl⟩,(ih (preserved known)).mpr rest⟩

theorem append {h xs ys t} : Trace h (xs ++ ys) t ↔ ∃ u, Trace h xs u ∧ Trace u ys t :=
  Flow.Series.trace_append

theorem continuation {h xs ys t} (known : Extends h) (ran : Trace h (xs ++ ys) t) :
    ∃ u, Trace h xs u ∧ Extends u ∧ u.nodes.length = h.nodes.length + 2 * xs.length ∧
      (∀ i o, h.node i = some o → u.node i = some o) ∧ Ran u ys t := by
  obtain ⟨u,first,last⟩ := append.mp ran
  have prev := (trace_iff known).mp first
  have more : Extends u := fun i o old => prev.frame (known i o old)
  exact ⟨_,first,more,prev.growth,fun _ _ => prev.frame,(trace_iff more).mp last⟩

def Complete (xs : Program) : Prop := ∃ t, Trace RegExpInvalid.initial xs t

theorem complete_iff {xs} : Complete xs ↔ Verified xs :=
  ⟨fun ⟨t,run⟩ => ⟨t,(trace_iff start).mp run⟩,fun ⟨t,ok⟩ => ⟨t,(trace_iff start).mpr ok⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpUnicodeError.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpUnicodeError.ErrorFlow
