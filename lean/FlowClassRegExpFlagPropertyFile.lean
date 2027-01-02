import FlowClassRegExpFlagSubject

/-! The ordinary property helper runs in the heap left by the probes.
    Any callback policy and any request expansion give the same proof.
    For a getter's own data properties the final state includes deletion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlagProperty.FlagFlow
open Objects
open Values (Datum Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence closed closed_iff)
open IntrinsicOwn (Part)
open StringFlags (prototype origin)
open Flow.Linear (inject inject_iff expectTrue Confirms)
open PropertyComposition (Invocation seq seq_iff)
variable {sys : Flow.System (Heap Unit) Invocation Unit}

def helper (call : Calls Unit) (p : Program) : PropertyComposition.Code Unit :=
  let s := p.site
  match p.focus with
  | .owner => inject (remove prototype s.key true false)
  | .function k =>
    PropertyComposition.probe call s.fn k.key (.primitive (k.value s)) k.trial false

def Checked (call : Calls Unit) (p : Program) (t : Heap Unit) : Prop :=
  let s := p.site
  match p.focus with
  | .owner => t = s.result.setNode prototype (origin.erase s.key)
  | .function k =>
    Properties.Probed call s.result s.fn k.key (.primitive (k.value s)) k.trial false t

theorem helper_iff {p call t} :
    Runs sys (helper call p) p.site.result () t ↔ Checked call p t := by
  dsimp only [helper,Checked]
  cases p.focus with
  | owner =>
    rw [inject_iff,remove_result (holder _) (nodes _).2.1 rfl]
    exact ⟨fun ok => ok.2.2,fun eq => ⟨rfl,rfl,eq⟩⟩
  | function => exact PropertyComposition.probe_iff

theorem tested_iff {p} :
    Subject p ∧ (∀ call, ∃ t, Checked call p t) ↔ Tested p := by
  dsimp only [Subject,Checked,Tested]
  cases p.focus with
  | owner =>
    exact ⟨fun ⟨⟨v,w,slot⟩,_⟩ => ⟨v,w,holder _,slot,hidden _,deleted _⟩,
      fun ⟨v,w,_,slot,_⟩ => ⟨⟨v,w,slot⟩,fun _ => ⟨_,rfl⟩⟩⟩
  | function =>
    exact ⟨fun ⟨⟨w,v,slot⟩,tried⟩ => ⟨w,v,function _,slot,tried⟩,
      fun ⟨w,v,_,slot,tried⟩ => ⟨⟨w,v,slot⟩,tried⟩⟩

def program (call : Calls Unit) (p : Program) : PropertyComposition.Code Unit :=
  (inject (beforeHelper p.site p.probes)).bind fun _ =>
    seq (inject (subject p)) (helper call p)

abbrev Expansion := Flow.Expansion (Heap Unit) Invocation Unit

def Trace (exp : Expansion) (call : Calls Unit) (p : Program) (t : Heap Unit) : Prop :=
  Flow.VM.Trace exp (Flow.VM.start (program call p) p.site.initial)
    (Flow.VM.start (.done ()) t)

theorem trace_iff {exp call p t} :
    Trace exp call p t ↔ Before p.site p.probes ∧ Subject p ∧ Checked call p t := by
  rw [Trace,Flow.VM.execution_iff,program,continue_iff,seq_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨u,first,ran⟩
    obtain ⟨ok,rfl⟩ := subject_iff.mp (inject_iff.mp first)
    exact ⟨ok,helper_iff.mp ran⟩
  rintro ⟨ok,ran⟩
  exact ⟨_,inject_iff.mpr (subject_iff.mpr ⟨ok,rfl⟩),helper_iff.mpr ran⟩

def Complete (p : Program) := ∀ call, ∃ t, ∀ exp, Trace exp call p t

theorem complete_iff {p} : Complete p ↔ Verified p := by
  rw [Verified,← tested_iff]
  constructor
  · intro all
    let exp : Expansion := fun _ => .blocked "unused request"
    obtain ⟨_,hit⟩ := all (fun _ _ _ h => (.typeError,h))
    obtain ⟨checked,ok,_⟩ := trace_iff.mp (hit exp)
    refine ⟨checked,ok,?_⟩
    intro call
    obtain ⟨t,ran⟩ := all call
    exact ⟨t,(trace_iff.mp (ran exp)).2.2⟩
  rintro ⟨checked,ok,all⟩ call
  obtain ⟨t,hit⟩ := all call
  exact ⟨t,fun _ => trace_iff.mpr ⟨checked,ok,hit⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegexpFlagProperty.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegexpFlagProperty.FlagFlow
