import FlowClassStringHintStep

/-! Concatenate independently interpreted blocks of declarations and String conversion calls. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringHint.HintFlow
open Objects
open Flow.Linear (effect machine insist expectTrue Confirms fetch)
open StringScripts (World State)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open StringCoercion (Frame)
open StringCreation (boxes)

def Trace (x : Frame) (xs : Program) (t : Frame) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile row xs) x) (Flow.VM.start (.done ()) t)

theorem trace_iff {x xs t} : Trace x xs t ↔ Runs x xs t := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs generalizing x with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun all => by cases all; rfl⟩
  | cons s xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩; exact .more (row_iff.mp one) (ih.mp tail)
    intro all
    cases all with
    | more one tail => exact ⟨_,row_iff.mpr one,ih.mpr tail⟩

theorem append {x xs ys t} : Trace x (xs ++ ys) t ↔ ∃ u, Trace x xs u ∧ Trace u ys t :=
  Flow.Series.trace_append

def Complete (xs : Program) : Prop := ∃ t, Trace initial xs t

theorem complete_iff {xs} : Complete xs ↔ Verified xs :=
  ⟨fun ⟨t,ran⟩ => ⟨t,trace_iff.mp ran⟩,fun ⟨t,ok⟩ => ⟨t,trace_iff.mpr ok⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringCreationScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringHint.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringHint.HintFlow
