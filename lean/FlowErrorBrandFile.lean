import FlowErrorBrandSequence
import FlowErrorBrandStatic
import FlowErrorBrandSpoof

/-!
Error.isError has separate plain, constructor-helper, foreign and
dynamic profiles. Keep the same complete source restrictions. The
helper and foreign realm choices are fixed by parsing, and the check
sequence derives readiness of the final heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorBrandComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open ErrorRender (text noGetters ownsData)
open ErrorIdentity (V Store Target Subject Check Profile Ready seed ready)
open GlobalVisibility (ascii varKey)
open Values (Text)
variable {h t : Store} {v : V} {i : ObjectId}
  {obj : Objects.Object} {b : Bool} {r : Target} {k : ErrorIdentity.Kind}

open ErrorIdentity (lex parse approved)
variable {p : ErrorIdentity.Program} {profile : Profile}

def Executed : ErrorIdentity.Program → Prop
  | .checks _ cs => (!cs.isEmpty) = true ∧ ∃ final, Trace (run cs) seed () final
  | .fake expected => Fake expected
  | .ctor expected => Trace (ctor expected) seed .typeError seed
  | .named s => Trace name seed s seed

theorem executed_iff : Executed p ↔ ErrorIdentity.Runs p := by
  cases p with
  | checks =>
    constructor
    · rintro ⟨nonempty,_,path⟩
      exact ⟨nonempty,_,(run_iff ready).mp path,preserved ready path⟩
    · rintro ⟨nonempty,_,ran,_⟩
      exact ⟨nonempty,_,(run_iff ready).mpr ran⟩
  | fake => exact fake_iff.trans ErrorIdentity.fake_iff.symm
  | ctor => exact ctor_iff
  | named => exact named

def Observed (mode : Profile) (q : ErrorIdentity.Program) : Prop :=
  q.profile = mode ∧ Executed q

theorem observed_iff : Observed profile p ↔ ErrorIdentity.Observed profile p :=
  and_congr Iff.rfl executed_iff

theorem approved_iff : approved profile p = true ↔ Observed profile p :=
  ErrorIdentity.approved_iff.trans observed_iff.symm

def Pass (profile : Profile) (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed profile p

theorem pass_iff {strict src} : Pass profile strict src ↔ ErrorIdentity.Pass profile strict src := by
  constructor
  · rintro ⟨_,_,input,parsed,path⟩; exact ⟨_,_,input,parsed,observed_iff.mp path⟩
  · rintro ⟨_,_,input,parsed,ran⟩; exact ⟨_,_,input,parsed,observed_iff.mpr ran⟩

theorem verified {raw header body : String} {ts p profile}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved profile p = true) (strict : Bool) : Pass profile strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {strict src} (ok : Pass profile strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved profile p = true :=
  ErrorIdentity.Pass.replay (pass_iff.mp ok)

end JsProof.Test262.ErrorBrandComposition
