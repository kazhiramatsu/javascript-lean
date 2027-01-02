import FlowClassRegExpTemplateBatch

/-! The script supplies a shared source text. All loops run on one heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpTemplate.TemplateFlow
open Objects
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (effect sequence machine fetch expectTrue Confirms isolate)
open Values (Text)
open StringScripts (State World)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate)
open RegExpMatch.AccessFlow (check_effect checked resolves assign)
open RegExpModifier.ModifierFlow (write_effect pending)
open RegExpModifier.CompileFlow (beginSyntax begin_effect)
open Objects.Iteration
open RegExpDot (owner layout)
open StringScripts (proto)
open Flow.IndexedLoop (walk)

def Trace (s : Text) (x : World) (xs : List Batch) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile (batch s) xs) x) (Flow.VM.start (.done ()) t)

theorem trace_iff {s x xs t} : Trace s x xs t ↔ Executed s xs x t := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs generalizing x with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun all => by cases all; rfl⟩
  | cons s xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩; exact .cons (looped.mp one) (ih.mp tail)
    intro all
    cases all with
    | cons one tail => exact ⟨_,looped.mpr one,ih.mpr tail⟩

theorem append {s x xs ys t} : Trace s x (xs ++ ys) t ↔ ∃ u, Trace s x xs u ∧ Trace s u ys t :=
  Flow.Series.trace_append

def Complete (p : Program) : Prop := ∃ t, Trace p.source initial p.batches t

theorem complete_iff {xs} : Complete xs ↔ Verified xs :=
  ⟨fun ⟨t,ran⟩ => ⟨t,trace_iff.mp ran⟩,fun ⟨t,ok⟩ => ⟨t,trace_iff.mpr ok⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpTemplate.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpTemplate.TemplateFlow
