import FlowErrorOptionTask
import Test262ErrorCause

/-!
The recognized constructor group, bounds on source strings and required
attributes are input checks. Operational acceptance requires an actual
run over the shared initial heap. Its final heap recovers the complete
witness, including preservation of the underlying intrinsics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorCauseComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ErrorTextComposition (Operation)
open ErrorCause (V Access causeKey hidden)
open Objects (Heap ObjectId Key)
open Flow.ObjectEffect (next)
open Values (Text)
open ErrorCause (Choice Task Store)
open ErrorIdentity (Ready Target)
open ErrorBrandComposition (place place_iff)
open ErrorRender (text noGetters)
open ErrorRenderComposition (normal normal_iff read read_iff put put_iff)
open GlobalVisibility (ascii)
variable {h t : Store} {i : ObjectId} {v : V} {k : Key} {s : Text}
  {kind : ErrorIdentity.Kind} {obj : Objects.Object} {q : Choice} {m : Option Text}

open ErrorCause (base admissible lex parse approved)
variable {p : ErrorCause.Program} {helper : Bool}

def Observed (helper : Bool) (p : ErrorCause.Program) : Prop :=
  p.group.nativeLoop = helper ∧ admissible p = true ∧ p.flags.matches ∧
    ∃ out, Trace (run p.jobs) base () out

theorem observed_iff : Observed helper p ↔ ErrorCause.Observed helper p := by
  constructor
  · rintro ⟨profile,valid,attrs,t,path⟩
    exact ⟨profile,valid,attrs,t,(run_iff ErrorCause.initial
      (ErrorCause.plan p (ErrorCause.admissible_message valid))).mp path⟩
  · rintro ⟨profile,valid,attrs,t,seq,_⟩
    exact ⟨profile,valid,attrs,t,sequence_trace seq⟩

theorem approved_iff : approved helper p = true ↔ Observed helper p :=
  ErrorCause.approved_iff.trans observed_iff.symm

def Pass (helper : Bool) (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed helper p

theorem pass_iff {strict src} : Pass helper strict src ↔ ErrorCause.Pass helper strict src := by
  constructor
  · rintro ⟨_,_,input,parsed,path⟩; exact ⟨_,_,input,parsed,observed_iff.mp path⟩
  · rintro ⟨_,_,input,parsed,ran⟩; exact ⟨_,_,input,parsed,observed_iff.mpr ran⟩

theorem verified {raw header body : String} {ts p helper}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved helper p = true) (strict : Bool) : Pass helper strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {strict src} (ok : Pass helper strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved helper p = true :=
  ErrorCause.Pass.replay (pass_iff.mp ok)

theorem Pass.native_iterations {strict src} (pass : Pass true strict src) :
    ∃ ts p t, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Trace (run p.jobs) base () t ∧ p.jobs.length = if p.cause.isSome then 28 else 7 := by
  obtain ⟨ts,p,t,spell,parsed,done,n⟩ := (pass_iff.mp pass).native_iterations
  exact ⟨ts,p,t,spell,parsed,sequence_trace done,n⟩

end JsProof.Test262.ErrorCauseComposition
