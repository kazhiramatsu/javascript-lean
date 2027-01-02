import FlowGlobalVisibilityRealm

/-!
Construct a fresh global projection, enter the selected frame and
declare the loop variable there. Probes issue ordinary property reads
in source order and reject a null result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalVisibilityComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key ObjectId Calls)
open Values (Text)
open GeneratorMeta (V)
open Constants (Addresses Site)
open GlobalVisibility (Store Binding Related Hidden Loop Known Installed Readable Checks
  Setup ObjectAt varKey identify ascii)
open FunctionNewComposition (read read_iff put put_iff)
variable {p : Script} {strict dynamic : Bool} {call : Hook} {h t : Store} {b : Binding}
  {i fn : ObjectId} {ids : Addresses} {tests ks : List Text} {k : Text}

def declare : Binding → Code Store Unit
  | .declarative => .done ()
  | .property slot cfg => define (.string slot) (.data .undef true true cfg)

theorem declare_eq (b : Binding) (g) :
    store (declare b) (ObjectAt g) = some (ObjectAt (b.declare g)) := by
  cases b <;> rfl

def setup (call : Hook) (p : Script) (strict : Bool) (ids : Addresses) (fn : ObjectId) :
    Code Store Unit :=
  (realm p ids).bind fun _ => (enter call ids fn p.frame).bind fun _ =>
    if p.loop then declare (p.binding strict) else .done ()

theorem setup_eq (call p strict ids fn h) :
    store (setup call p strict ids fn) h = some (p.begin strict ids fn) := by
  rw [setup,store_prefix (realm_eq ..),store_prefix (enter_eq (GlobalVisibility.ordinary_start p strict ids fn) call),
    GlobalVisibility.Program.begin]
  dsimp only
  cases p.loop with
  | true => exact declare_eq ..
  | false => rfl

def checks (call : Hook) : List Text → Code Store Unit
  | [] => .done ()
  | k::ks => (read call 0 (.string k) 1).bind fun v =>
    require (v ≠ .primitive .null) (checks call ks)

theorem checks_ok (call : Hook) (valid : Checks ids h tests) :
    store (checks call tests) h = some h := by
  induction valid with
  | done => rfl
  | more first _ ih =>
    obtain ⟨_,_,_,nn,access⟩ := first
    rw [checks,store_continue (trace_iff.mp (read_iff.mpr (access call))),require,ite_eq_left nn]
    exact ih

end JsProof.Test262.GlobalVisibilityComposition
