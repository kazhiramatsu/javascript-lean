import Test262Reflexivity
import Test262ResourcePromise

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.ResourcePromise.Controls
open Objects
open Objects.Resources (Invocation Entry Phase)

def log : Resources.Invoke (List Invocation) := fun call h =>
  let t := {h with extra := {h.extra with store := h.extra.store ++ [call]}}
  some (if call.fn = 3 then .ok .undef else .error (.object call.fn),t)

def seed : Resources.State (List Invocation) := {nodes := List.replicate 11 {},extra := {store := []}}
def value := Objects.Value.symbol 42
def entries : List Entry := [.use 2 4,.defer 3,.adopt 1 value]
def trial := Resources.drain 10 log entries (.ok value) seed

theorem order : trial.map (fun r => r.2.extra.store) =
    some [⟨2,.object 4,[]⟩,⟨3,.undef,[]⟩,⟨1,.undef,[value]⟩] := by kernel_rfl

def failure (x : Except Objects.Value Objects.Value) : Option Objects.Value :=
  match x with
  | .ok _ => none
  | .error e => some e

theorem throws : trial.map (fun r => (failure r.1,r.2.node 11,r.2.extra.errorData 11)) =
    some (some (.object 11),some (Resources.wrapper 10 (.object 1) (.object 2)),true) := by kernel_rfl

theorem firstFailure :
    (Resources.drain 10 log [.defer 1,.defer 3] (.ok value) seed).map
      (fun r => (failure r.1,r.2.nodes)) = some (some (.object 1),seed.nodes) := by kernel_rfl

def world : World := {extra := {store := {}}}
def ready := (Resources.create .async 5 world).2

theorem noReentry :
    (Resources.beginDispose .async (.object 0)
      (Resources.beginDispose .async (.object 0)
        (Resources.install 0 .async (.pending entries) ready)).2).1 = .normal [] := by kernel_rfl

theorem wrongBrand :
    (immediate 6 8 (.object 0) (Resources.create .sync 5 world).2).map
      (fun r => (receipt r.1 r.2,r.2.extra.store.jobs.unhandled)) =
      some (some (.settled (.rejected (.object 2))),[0]) := by kernel_rfl

theorem noAwait :
    (immediate 6 8 (.object 0) ready).map (fun r => (receipt r.1 r.2,r.2.extra.store.jobs.queue)) =
      some (some (.settled success),[]) := by kernel_rfl

end JsProof.Test262.ResourcePromise.Controls

#print axioms JsProof.Objects.Resources.installed
#print axioms JsProof.Objects.Resources.frame
#print axioms JsProof.Objects.Resources.own
#print axioms JsProof.Objects.Resources.incompatible
#print axioms JsProof.Objects.Resources.absent
#print axioms JsProof.Objects.Resources.allocated
#print axioms JsProof.Objects.Resources.closed
#print axioms JsProof.Objects.Resources.started
#print axioms JsProof.Objects.Resources.moved
#print axioms JsProof.Objects.Resources.pushed
#print axioms JsProof.Objects.Resources.closed_push
#print axioms JsProof.Objects.Resources.no_calls_on_reentry
#print axioms JsProof.Objects.Resources.suppressed
#print axioms JsProof.Objects.Resources.kept
#print axioms JsProof.Objects.Resources.single
#print axioms JsProof.Objects.Resources.nested
#print axioms JsProof.Objects.Resources.drain_iff
#print axioms JsProof.Objects.Resources.deterministic
#print axioms JsProof.Objects.Resources.append
#print axioms JsProof.Objects.Resources.repeat_dispose
#print axioms JsProof.Objects.Resources.sync_started
#print axioms JsProof.Test262.ResourcePromise.created
#print axioms JsProof.Test262.ResourcePromise.settle
#print axioms JsProof.Test262.ResourcePromise.no_wait
#print axioms JsProof.Test262.ResourcePromise.wrong_receiver
#print axioms JsProof.Test262.ResourcePromise.Controls.order
#print axioms JsProof.Test262.ResourcePromise.Controls.throws
#print axioms JsProof.Test262.ResourcePromise.Controls.firstFailure
#print axioms JsProof.Test262.ResourcePromise.Controls.noReentry
#print axioms JsProof.Test262.ResourcePromise.Controls.wrongBrand
#print axioms JsProof.Test262.ResourcePromise.Controls.noAwait
