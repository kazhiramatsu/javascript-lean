import FlowErrorRenderGeneric
import FlowErrorRenderReplace

/-!
Every supported Script is checked in the original sparse realm. The
universal quantifiers expose independence from external call and text
conversion operations. The generic list keeps its full store and its
growth follows from the list execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorRenderComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Objects.ErrorText (nameKey messageKey defaultName)
open Objects.Conversion (toStringKey)
open ErrorRender (V Store text initial make Input Assertion noGetters)
open GlobalVisibility (ascii varKey)
open Values (Text)
variable {h t : Store} {call : Calls} {op : Methods} {v : V}
  {i : ObjectId} {x : Input} {a : Assertion} {k : Key} {n : Nat}

open ErrorRender (lex parse approved)
variable {p : ErrorRender.Program}

def Observed : ErrorRender.Program → Prop
  | .instanceCall input claim => Instance input claim
  | .generic xs => (!xs.isEmpty) = true ∧ ∀ methods dispatch, ∃ final,
      Trace (run methods dispatch xs) initial () final
  | .changeMethod construct a b => ∀ methods dispatch, ∃ final,
      Trace (twice methods dispatch construct) initial (text a,text b) final
  | .prototype s => ∀ dispatch, ∃ final, Trace (prototype dispatch) initial (text s) final

theorem approved_iff : approved p = true ↔ Observed p := by
  cases p with
  | instanceCall =>
    rw [approved,Bool.and_eq_true,decide_eq_true_eq,Observed,instance_iff]
  | generic xs =>
    rw [approved,Bool.and_eq_true,Observed]
    have init : ErrorRender.Prototypes initial := ⟨rfl,rfl⟩
    constructor
    · rintro ⟨seen,yes⟩
      obtain ⟨final,steps⟩ := ErrorRender.visited yes init
      exact ⟨seen,fun _ _ => ⟨final,(run_iff init).mpr ⟨yes,steps⟩⟩⟩
    · rintro ⟨seen,steps⟩
      obtain ⟨_,path⟩ := steps (ErrorRender.ops noGetters) noGetters
      exact ⟨seen,((run_iff init).mp path).1⟩
  | changeMethod construct a b =>
    rw [approved,decide_eq_true_eq,Observed]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact fun m d => ⟨_,switched m d construct⟩
    · intro observe
      obtain ⟨_,path⟩ := observe (ErrorRender.ops noGetters) noGetters
      obtain ⟨eq,same⟩ := Prod.mk.inj (retained path).2.2.2.2
      exact ⟨Values.Datum.text.inj (Objects.Value.primitive.inj eq),
        Values.Datum.text.inj (Objects.Value.primitive.inj same)⟩
  | prototype s =>
    rw [approved,decide_eq_true_eq,Observed]
    constructor
    · rintro rfl
      exact fun d => ⟨_,plain d⟩
    · intro observe
      obtain ⟨_,path⟩ := observe noGetters
      exact Values.Datum.text.inj (Objects.Value.primitive.inj (lacks path).2.2)

theorem observed_iff : Observed p ↔ ErrorRender.Observed p :=
  approved_iff.symm.trans ErrorRender.approved_iff

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ ErrorRender.Pass strict src := by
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
  ErrorRender.Pass.replay (pass_iff.mp ok)

theorem Pass.calls {strict src xs} (ok : Pass strict src)
    (generic : ∀ ts, LexedWith lex strict src ts → parse ts = some (.generic xs))
    (methods : Methods) (dispatch : Calls) :
    ∃ final, Trace (run methods dispatch xs) initial () final ∧
      final.nodes.length = 5 + xs.length := by
  obtain ⟨ts,p,spell,parsed,path⟩ := ok
  cases Option.some.inj (parsed.symm.trans (generic ts spell))
  obtain ⟨_,trace⟩ := path.2 methods dispatch
  exact ⟨_,trace,growth ⟨rfl,rfl⟩ trace⟩

end JsProof.Test262.ErrorRenderComposition
