import FlowParameterScopeEnvironment
import Test262ParameterScopeClosure

/-!
Capture writes a closure containing the referencing chain. Invocation
performs a new name lookup in the invocation store. Writes to a captured
binding remain visible, including those performed after the caller exits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ParameterScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ParameterScope (Store Cell Region Closure Chain globals parameters variables)
open Values (Datum)
variable {s t : Store} {name : String} {env : Chain} {r : Region} {v : Datum}

open ParameterScope (Capture)

theorem assign_iff {value : Cell} : Trace (assign name env value) s () t ↔
    ∃ scope old, ParameterScope.Resolves s name env scope ∧
      s.slot scope name = some (some old) ∧ t = s.put scope name (some value) := by
  rw [Trace,store_trace,assign_eq]
  constructor
  · exact ParameterScope.assigned
  · rintro ⟨scope,old,found,live,rfl⟩
    rw [Store.assign,ParameterScope.resolve_iff.mpr found]
    dsimp only [Bind.bind,Option.bind]
    rw [live]; rfl

def save (cap : Capture) (chain : Chain) : Code Store Unit :=
  assign cap.destination chain (.function ⟨chain,cap.reference⟩)

theorem save_eq (cap : Capture) (chain : Chain) (s : Store) :
    store (save cap chain) s = cap.save s chain :=
  assign_eq _ _ _ _

theorem saved {cap : Capture} (run : Trace (save cap env) s () t) :
    ∃ scope, ParameterScope.Resolves s cap.destination env scope ∧
      t.slot scope cap.destination = some (some (.function ⟨env,cap.reference⟩)) := by
  rw [Trace,store_trace,save_eq] at run
  exact ParameterScope.saved run

def invoke (f : Closure) : Code Store Datum :=
  (read f.name f.outer).bind fun cell =>
    match cell with
    | .value value => .done value
    | .function _ => .blocked "expected a value"

theorem invoke_eq (f : Closure) (s : Store) :
    effect (invoke f) s = (f.invoke s).map fun result => (result,s) := by
  rw [invoke,sequence,read_eq,Closure.invoke]
  cases s.read f.name f.outer with
  | none => rfl
  | some a => cases a <;> rfl

theorem invoke_iff {f : Closure} : Trace (invoke f) s v t ↔
    (∃ scope, ParameterScope.Resolves s f.name f.outer scope ∧
      s.slot scope f.name = some (some (.value v))) ∧ s = t :=
  (on_store (invoke_eq ..)).trans (and_congr ParameterScope.invoked_iff Iff.rfl)

end JsProof.Test262.ParameterScopeComposition
