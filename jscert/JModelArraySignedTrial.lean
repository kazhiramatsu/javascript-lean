import JModelArraySignedRead

/-!
One trial writes length before selecting the actual method. Only a
normally returned primitive can reach the source comparison and
post-call property read. The work limit belongs to the executable
procedure and is kept out of the semantic step.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.SignedLengthVM
open Objects Test262
open Test262.ArrayCoercion (Memory src inert)
open Test262.ArraySigned (Trial Observed)
open GeneratorMeta (V)
open Flow.Linear (Code machine effect require require_iff)
open Flow.ObjectEffect (normal normal_iff inspect inspect_iff)
open Flow (Runs)
open Assign (lengthKey)
open ArrayConversionVM (get gets assign assigned assignment call called_iff call_iff guarded)
open ArrayLengthVM (Run)
variable {h t u : Memory} {v w : V} {x : Trial}

def readback (x : Trial) (v : V) : Code Memory Unit :=
  normal (get src lengthKey (.object src)) fun w =>
    (expect v w x.check).bind fun _ => inspect fun t =>
      decide (t.extra.log = ArraySigned.log x.length)

theorem stable {d : Option Descriptor}
    (got : Objects.Read inert h (.object src) d (.normal w,u)) : h = u := by
  cases got <;> rfl

theorem readback_iff : Runs machine (readback x v) h () t ↔
    h = t ∧ ∃ w, Get inert t src lengthKey (.object src) t.nodes.length (.normal w,t) ∧
      Observed v w x.check ∧ t.extra.log = ArraySigned.log x.length := by
  rw [readback,normal_iff]
  constructor
  · rintro ⟨w,u,load,other⟩
    rw [Flow.Linear.runs_iff,gets] at load
    have result := Objects.get_iff.mpr load
    obtain ⟨_,_,data⟩ := result
    cases stable data
    obtain ⟨⟨⟩,_,probe,check⟩ := Flow.Runs.bind_iff.mp other
    obtain ⟨seen,rfl⟩ := expect_iff.mp probe
    obtain ⟨counts,rfl⟩ := inspect_iff.mp check
    exact ⟨rfl,w,Objects.get_iff.mpr load,seen,of_decide_eq_true counts⟩
  · rintro ⟨rfl,w,got,seen,counts⟩
    refine ⟨w,h,?_,Flow.Runs.bind_iff.mpr ⟨(),h,expect_iff.mpr ⟨seen,rfl⟩,
      inspect_iff.mpr ⟨decide_eq_true counts,rfl⟩⟩⟩
    rw [Flow.Linear.runs_iff,gets]
    exact Objects.get_iff.mp got

def assertion (x : Trial) (v : V) : V → Code Memory Unit
  | .primitive d => require (Harness.strict d x.result = true) (readback x v)
  | _ => .blocked "expected a primitive method result"

def trial (x : Trial) : Code Memory Unit :=
  (supply x.length).bind fun v =>
  (assign src lengthKey v).bind fun _ =>
    normal (call src x.method.goal) (assertion x v)

theorem phases : Runs machine (trial x) h () t ↔
    ∃ v a b d w, Runs machine (supply x.length) h v a ∧
      Runs machine (assign src lengthKey v) a () b ∧
      Run (call src x.method.goal) b (.normal (.primitive d),t) ∧
      Harness.strict d x.result = true ∧
      Get inert t src lengthKey (.object src) t.nodes.length (.normal w,t) ∧
      Observed v w x.check ∧ t.extra.log = ArraySigned.log x.length := by
  rw [trial,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨v,a,input,rest⟩
    obtain ⟨⟨⟩,b,stored,remaining⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨result,_,ran,test⟩ := normal_iff.mp remaining
    cases result with
    | primitive d =>
      obtain ⟨matched,next⟩ := require_iff.mp test
      obtain ⟨rfl,w,read,seen,log⟩ := readback_iff.mp next
      exact ⟨v,a,b,d,w,input,stored,Flow.VM.execution_iff.mpr ran,matched,read,seen,log⟩
    | _ => cases test
  · rintro ⟨v,a,b,d,w,input,stored,ran,matched,read,seen,log⟩
    exact ⟨v,a,input,Flow.Runs.bind_iff.mpr ⟨(),b,stored,normal_iff.mpr
      ⟨.primitive d,t,Flow.VM.execution_iff.mp ran,require_iff.mpr
        ⟨matched,readback_iff.mpr ⟨rfl,w,read,seen,log⟩⟩⟩⟩⟩

theorem step_iff : Runs machine (trial x) h () t ↔ ArraySigned.Step h x t := by
  rw [phases]
  constructor
  · rintro ⟨v,a,b,d,w,input,stored,ran,matched,read,seen,log⟩
    exact ⟨⟨v,a,b,d,w,supply_iff.mp input,assigned.mp stored,called_iff.mp ran,matched,read,seen⟩,log⟩
  · rintro ⟨⟨v,a,b,d,w,input,stored,ran,matched,read,seen⟩,log⟩
    exact ⟨v,a,b,d,w,supply_iff.mpr input,assigned.mpr stored,called_iff.mpr ran,matched,read,seen,log⟩

theorem executable : ArraySigned.step h x = some t ↔
    ArraySigned.enabled x = true ∧ Runs machine (trial x) h () t := by
  constructor
  · intro ok
    obtain ⟨_,allow,_⟩ := GeneratorMeta.unpack ok
    exact ⟨GeneratorMeta.guarded allow,step_iff.mpr (ArraySigned.stepped ok)⟩
  · rintro ⟨allow,ran⟩
    obtain ⟨v,a,b,d,w,input,stored,result,matched,read,seen,log⟩ := phases.mp ran
    have got := (readable (meaningful (supply_iff.mp input) seen)).mp read
    rw [ArraySigned.step,guarded allow,input_iff.mpr input]
    dsimp only [Bind.bind,Option.bind]
    rw [assignment.mpr stored]
    dsimp only [Option.bind]
    rw [call_iff.mpr result]
    dsimp only [Option.bind]
    rw [guarded matched,got]
    dsimp only [Option.bind]
    rw [guarded (check_iff.mpr seen),guarded (decide_eq_true log)]
    rfl

end JsProof.JSCert.Registered.SignedLengthVM
