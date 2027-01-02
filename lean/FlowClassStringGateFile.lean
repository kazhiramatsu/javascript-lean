import FlowClassStringGateProduce

/-! Call and construct check their respective internal methods. A missing method fails before any function body runs and preserves the heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringGate.GateFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect machine insist expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (V Code)
open StringCreation (initial boxes)
open StringCreation.CreationFlow (call call_iff)

def attempt (form : Form) (role : Kind) : Code (Objects.Completion V) :=
  if supported form role then .blocked "not a rejected invocation" else .done .typeError

theorem attempt_iff {form role h t} :
    Runs machine (attempt form role) h .typeError t ↔ Rejects form role ∧ t = h := by
  rw [attempt,← rejects_iff]
  cases supported form role with
  | true => exact ⟨fun no => (by cases no),fun ⟨bad,_⟩ => by cases bad⟩
  | false =>
    constructor
    · intro ran; cases ran; exact ⟨rfl,rfl⟩
    rintro ⟨_,rfl⟩
    exact .done

def program (p : Program) : Code (Objects.Completion V) :=
  (origin p.target).bind fun r => attempt p.attempt r.role

def Trace (p : Program) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) initial)
    (Flow.VM.start (.done .typeError) t)

theorem trace_iff {p t} : Trace p t ↔
    ∃ r, Produced p.target r ∧ Rejects p.attempt r.role ∧ r.state = t := by
  rw [Trace,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨r,h,first,last⟩
    obtain ⟨made,eq⟩ := origin_iff.mp first
    obtain ⟨reject,rfl⟩ := attempt_iff.mp last
    exact ⟨r,made,reject,eq⟩
  rintro ⟨r,made,reject,rfl⟩
  exact ⟨r,_,origin_iff.mpr ⟨made,rfl⟩,attempt_iff.mpr ⟨reject,rfl⟩⟩

theorem both_forms {x r} (got : Runs machine (origin x) initial r r.state)
    (notIntrinsic : x ≠ .intrinsic) (form : Form) : Trace ⟨x,form⟩ r.state := by
  have made := (origin_iff.mp got).1
  have no := both made notIntrinsic
  exact trace_iff.mpr ⟨r,made,by cases form; exact no.1; exact no.2,rfl⟩

def Complete (p : Program) := ∃ t, Trace p t

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨_,run⟩
    obtain ⟨r,made,no,_⟩ := trace_iff.mp run
    exact ⟨r,made,no,MethodFacts.native_instance⟩
  rintro ⟨r,made,no,_⟩
  exact ⟨_,trace_iff.mpr ⟨r,made,no,rfl⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringCreationScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringGate.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringGate.GateFlow
