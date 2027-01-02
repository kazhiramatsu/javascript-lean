import FlowErrorAbruptBare
import FlowErrorAbruptEach

/-!
The bare and primitive checks have fixed syntax. For a list of throws
assertions the handler validates the observed exception class and
passes the exceptional heap to the next request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorAbruptComposition
open Flow.Linear
open Flow.OrdinaryAccess (fresh)
open Flow.ObjectEffect (next)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Objects.ErrorText (nameKey messageKey)
open Objects.Conversion (toStringKey)
open ErrorRender (ops text)
open ErrorAbrupt (V Store quiet initial Field Bad Site Request Check)
open GlobalVisibility (ascii varKey)
open Values (Text)
variable {h t : Store} {v : V} {i : ObjectId}
  {status : Objects.Completion V} {req : Request} {check : Check}

open ErrorAbrupt (lex parse approved receivers globals boot)
variable {p : ErrorAbrupt.Program}

def Observed : ErrorAbrupt.Program → Prop
  | .bare => ∀ strict, Trace (bare strict .undef) initial .typeError globals
  | .each => receivers.length = 6 ∧ ∀ call, Trace (each call receivers) initial () initial
  | .calls cs => (!cs.isEmpty) = true ∧ ∃ out, Trace (run cs) initial () out

theorem approved_iff : approved p = true ↔ Observed p := by
  cases p with
  | bare => exact ⟨fun _ => unbound,fun _ => rfl⟩
  | each => exact ⟨fun _ => ⟨rfl,fun _ => all_receivers ..⟩,fun _ => rfl⟩
  | calls cs =>
    rw [approved,Bool.and_eq_true,Observed,ErrorAbrupt.sequence_iff boot]
    exact and_congr Iff.rfl (exists_congr fun _ => (run_iff boot).symm)

theorem observed_iff : Observed p ↔ ErrorAbrupt.Observed p :=
  approved_iff.symm.trans ErrorAbrupt.approved_iff

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ ErrorAbrupt.Pass strict src := by
  constructor
  · rintro ⟨_,_,input,parsed,path⟩; exact ⟨_,_,input,parsed,observed_iff.mp path⟩
  · rintro ⟨_,_,input,parsed,ran⟩; exact ⟨_,_,input,parsed,observed_iff.mpr ran⟩

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved p = true :=
  ErrorAbrupt.Pass.replay (pass_iff.mp ok)

theorem Pass.effects {strict src cs} (ok : Pass strict src)
    (calls : ∀ ts, LexedWith lex strict src ts → parse ts = some (.calls cs)) :
    ∃ out, Trace (run cs) initial () out := by
  obtain ⟨ts,_,spell,parsed,path⟩ := ok
  cases Option.some.inj (parsed.symm.trans (calls ts spell))
  exact path.2

end JsProof.Test262.ErrorAbruptComposition
