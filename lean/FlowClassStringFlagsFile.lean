import FlowClassStringFlagApply

/-! Carry both the slot table and the resulting heap across blocks.
    Keep non-emptiness as a separate file admission requirement. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFlags.FlagFlow
open Objects
open Flow.Linear (effect sequence machine fetch expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)
open StringScripts (World State Expected)
open StringScripts.StringFlow (Code V)
open Strings.Protocol (Input)

def Trace (x : Realm) (xs : Program) (t : Realm) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile row xs) x) (Flow.VM.start (.done ()) t)

theorem trace_iff {x xs t} : Trace x xs t ↔ Runs xs x t := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs generalizing x with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun all => by cases all; rfl⟩
  | cons s xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩; exact .cons (row_iff.mp one) (ih.mp tail)
    intro all
    cases all with
    | cons one tail => exact ⟨_,row_iff.mpr one,ih.mpr tail⟩

theorem append {x xs ys t} : Trace x (xs ++ ys) t ↔ ∃ u, Trace x xs u ∧ Trace u ys t :=
  Flow.Series.trace_append

def Complete (p : Program) : Prop := p.isEmpty = false ∧ ∃ t, Trace initial p t

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨a,t,ran⟩ => ⟨a,t,trace_iff.mp ran⟩,fun ⟨a,t,ok⟩ => ⟨a,t,trace_iff.mpr ok⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringFlagsScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringFlags.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringFlags.FlagFlow
