import FlowTryBindingsAccess
import FlowTryFlowCall
import Test262TryBindings

/-!
An inner call throws the object allocated by the setup trace. The
selected handler must return the expected primitive and leave precisely
that heap. Neither the closure nor the field path can choose a new heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryBindingsComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryBindings (Program World Origin literal useX noGetter key)
open ParameterScope (Store Region)
open Values (Datum)
open Objects (ObjectId)
variable {p : TryBindings.Program} {h t : World} {origin : Origin} {i : ObjectId} {v : Datum}

open TryBindings (lex parse check)

def handler (origin : Origin) : TryFlowComposition.Catch World Objects.Value
  | .object i => (access origin i).bind fun value => .done (.returned (.primitive value))
  | _ => .blocked "handler requires an object"

theorem handles (origin : Origin) :
    TryFlowComposition.Handles (some (handler origin)) (some (TryBindings.handler origin)) := by
  intro thrown s
  cases thrown with
  | object i =>
    rw [handler,sequence,access_eq,TryBindings.handler]
    cases TryBindings.access origin i s with
    | none => rfl
    | some pair => cases pair; rfl
  | primitive | symbol => rfl

def invoke (origin : Origin) (i : ObjectId) :=
  TryFlowComposition.call Objects.Value.undef .undef (.done (.thrown (.object i)))
    (some (handler origin)) none

theorem invoke_iff : Trace (invoke origin i) h (.ok (.primitive v)) t ↔
    TryBindings.Called origin i h v t :=
  TryFlowComposition.call_iff (fun _ => rfl) (handles origin) trivial

theorem binding : Trace (invoke .binding i) h (.ok (.primitive v)) t ↔ h = t ∧
    ∃ r, ParameterScope.Resolves h.extra "x" ParameterScope.variables r ∧
      h.extra.slot r "x" = some (some (.value v)) :=
  invoke_iff.trans TryBindings.binding_iff

theorem property : Trace (invoke .property i) h (.ok (.primitive v)) t ↔
    Objects.Get noGetter h i key (.object i) 2 (.normal (.primitive v),t) :=
  invoke_iff.trans TryBindings.property_iff

def Observed (p : TryBindings.Program) : Prop :=
  ∃ initial s, Trace (prepare p) {} initial s ∧
    Trace (invoke p.origin 1) initial (.ok (.primitive p.expected)) initial

theorem observed_iff : Observed p ↔ TryBindings.Observed p := by
  constructor
  · rintro ⟨initial,s,prepared,run⟩
    obtain ⟨rfl,rfl⟩ := prepare_iff.mp prepared
    exact invoke_iff.mp run
  · exact fun run => ⟨_,_,prepare_iff.mpr ⟨rfl,rfl⟩,invoke_iff.mpr run⟩

theorem check_iff : check p = true ↔ Observed p :=
  TryBindings.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ TryBindings.Pass strict src := by
  constructor
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mp run⟩
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mpr run⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  TryBindings.replay (pass_iff.mp ok)

end JsProof.Test262.TryBindingsComposition
