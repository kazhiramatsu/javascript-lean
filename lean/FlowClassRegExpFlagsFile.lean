import FlowClassRegExpFlagsCommand
import FlowClassRegExpFlagsBoundary

/-! Common-state traces for flags scripts. The finite layout classifier
    supplies a derivation. The converse for the relational script itself
    follows by replaying the constructor read and other observations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlags.AggregateFlow
open Objects
open Values (Text Datum)
open RegExpFlags (Flag)
open Flow.Linear (machine sequence emit fetch insist expectTrue effect_of_implements Confirms)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open StringFlags (accessor prototype)
open PrimitiveHome (key)
open Flow.OrdinaryAccess (get_iff)
open Flow.Linear renaming effect → eval

def Trace (h : World) (xs : Program) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile command xs) h) (Flow.VM.start (.done ()) t)

theorem append {h xs ys t} : Trace h (xs ++ ys) t ↔ ∃ u, Trace h xs u ∧ Trace u ys t :=
  Flow.Series.trace_append

theorem trace_iff {h xs t} : Trace h xs t ↔ Runs xs h t := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs generalizing h t with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => eq ▸ Runs.nil,fun yes => by cases yes; rfl⟩
  | cons s p ih =>
    rw [Flow.Series.cons]
    refine ⟨fun ⟨_,a,b⟩ => .cons (command_iff.mp a) (ih.mp b),?_⟩
    intro yes
    cases yes with
    | cons a b => exact ⟨_,command_iff.mpr a,ih.mpr b⟩

def Complete (p : Program) := p.any tested = true ∧ ∃ t, Trace initial p t

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨ok,_,ran⟩ => ⟨ok,_,trace_iff.mp ran⟩,fun ⟨ok,_,ran⟩ => ⟨ok,_,trace_iff.mpr ran⟩⟩

theorem checked {p} (ok : check p = true) : Complete p := complete_iff.mpr (verified ok)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringFlagsScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegexpFlags.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegexpFlags.AggregateFlow
