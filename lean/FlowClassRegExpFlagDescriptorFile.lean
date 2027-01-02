import FlowClassRegExpFlagWalk

/-! Descriptor scripts have three continuations after resolving a site.
    The deletion theorem retains its frame and the loop quantifies over
    every enumeration admitted by the original semantics. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlagDescriptor.DescriptorFlow
open Objects
open Values (Datum Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence closed closed_iff)
open IntrinsicOwn (Part)
open StringFlags (prototype origin)
open RegexpFlagProperty (Site nodes)
open RegexpFlagProperty.FlagFlow (Code property property_iff presence presence_iff remove remove_result
  beforeHelper beforeHelper_iff)
open Flow.Linear (Confirms expectTrue)

def erase (s : Site) (first done last : Bool) : Code Unit :=
  (presence prototype s.key first).bind fun _ => remove prototype s.key done last

theorem erase_iff {s : Site} {first done last} :
    (∃ t, Runs machine (erase s first done last) s.initial () t) ↔
      Verified (.remove s first done last) := by
  obtain ⟨node,slot,_⟩ := nodes s
  obtain ⟨erased,after,missing⟩ := Properties.delete_present node slot rfl
  constructor
  · rintro ⟨t,hit⟩
    obtain ⟨_,u,before,go⟩ := Runs.bind_iff.mp hit
    obtain ⟨seen,rfl⟩ := (presence_iff node).mp before
    obtain ⟨rfl,rfl,_⟩ := (remove_result node slot rfl).mp go
    refine ⟨node,seen,_,_,erased,after,?_,fun _ ne => origin.own_erase_other ne⟩
    rw [missing]
    rfl
  rintro ⟨_,seen,t,o,op,updated,final,_⟩
  cases Option.some.inj (op.symm.trans erased)
  cases Option.some.inj (updated.symm.trans after)
  rw [missing] at final
  refine ⟨s.initial.setNode prototype (origin.erase s.key),Runs.bind_iff.mpr ⟨(),_,(presence_iff node).mpr ⟨seen,rfl⟩,?_⟩⟩
  exact (remove_result node slot rfl).mpr ⟨rfl,final.symm,rfl⟩

def Permitted (s : Site) (xs : List Key) :=
  ∀ k, k ∈ xs → Properties.Enumerates s.initial prototype k

def Trace (s : Site) (op : Code Unit) (t : Heap Unit) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start op s.initial)
    (Flow.VM.start (.done ()) t)

theorem loop_trace {s first visible n} :
    (∀ xs, Permitted s xs → Trace s (loop s first visible n xs) s.initial) ↔
      Verified (.loop s first visible n) := by
  obtain ⟨node,slot,_⟩ := nodes s
  constructor
  · intro all
    have blank := all [] (fun _ mem => nomatch mem)
    obtain ⟨rfl,rfl,_⟩ := (loop_iff s).mp (Flow.VM.execution_iff.mp blank)
    refine ⟨node,?_,slot,rfl,hidden node slot rfl,?_⟩
    · rw [slot]
      rfl
    intro xs ok
    exact ((loop_iff s).mp (Flow.VM.execution_iff.mp (all xs ok))).2.2.1
  rintro ⟨_,seen,_,eq,_,visited⟩ xs ok
  rw [slot] at seen
  exact Flow.VM.execution_iff.mpr
    ((loop_iff s).mpr ⟨seen.symm,eq.symm,visited xs ok,rfl⟩)

def Complete : Program → Prop
  | .descriptor s xs => xs.isEmpty = false ∧ Trace s (beforeHelper s xs) s.result
  | .remove s a b c => ∃ t, Trace s (erase s a b c) t
  | .loop s a b n => ∀ xs, Permitted s xs → Trace s (loop s a b n xs) s.initial

theorem complete_iff {p} : Complete p ↔ Verified p := by
  cases p with
  | descriptor s xs =>
    rw [Complete,Verified,Trace,Flow.VM.execution_iff,beforeHelper_iff]
    exact ⟨fun ⟨ne,ok,_⟩ => ⟨ne,ok⟩,fun hit => ⟨hit.1,hit.2,rfl⟩⟩
  | remove s a b c =>
    rw [← erase_iff]
    exact ⟨fun ⟨t,run⟩ => ⟨t,Flow.VM.execution_iff.mp run⟩,
      fun ⟨t,hit⟩ => ⟨t,Flow.VM.execution_iff.mpr hit⟩⟩
  | loop => exact loop_trace

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegexpFlagDescriptor.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegexpFlagDescriptor.DescriptorFlow
