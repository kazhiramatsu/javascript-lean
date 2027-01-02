import FlowArrayFromTarget
import Test262IteratorCopy

/-! A user constructor allocates its receiver, logs the actual arguments
and can throw after those effects. The array constructor does not log a
custom call. Failed setup cannot manufacture an expected exception. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCopyComposition
open Flow.Linear (Code effect machine insist fetch)
open Flow (Runs)
open Flow.FromPlan (target arrayTarget attempt)
open Objects (ObjectId)
open IteratorCopy
variable {a : Attempt} {p : Program} {z : ResultState}

def allocated (a : Attempt) (size : Option Nat) (i : ObjectId) :
    Code Memory (Objects.Completion ObjectId) :=
  .read fun t =>
    let u := {t with extra := {t.extra with
      log := (Id.ctor,.object i,Objects.Iteration.ArrayFrom.args size)::t.extra.log}}
    .write u <| if a.ctor = .throwing then
      .read fun h =>
        let (e,last) := h.allocate {prototype := some Id.errorProto}
        .write {last with extra := {last.extra with error := some e}}
          (.done (.throwValue (.object e)))
    else .done (.normal i)

def create (a : Attempt) (c : Objects.Value) (size : Option Nat) :
    Code Memory (Objects.Completion ObjectId) :=
  if c = .object Id.arrayCtor then arrayTarget Id.arrayProto size
  else Flow.Linear.require (c = .object Id.ctor) <| fetch (setup a.ctor) fun o =>
    .read fun h =>
      let (i,t) := h.allocate o
      .write t (allocated a size i)

theorem construct_effect (a : Attempt) (c : Objects.Value) (size : Option Nat) (h : Memory) :
    effect (create a c size) h = construct a h c size := by
  rw [create,construct]
  by_cases array : c = .object Id.arrayCtor
  · rw [ite_eq_left array,ite_eq_left array,Flow.FromPlan.array_target]
  rw [ite_eq_right array,ite_eq_right array,Flow.Linear.require_eq]
  apply Flow.Linear.continue_eq
  intro
  apply Flow.Linear.lookup_eq
  intro o
  dsimp only [effect]
  by_cases raised : a.ctor = .throwing
  · rw [allocated,effect,effect,ite_eq_left raised,ite_eq_left raised]; rfl
  · rw [allocated,effect,effect,ite_eq_right raised,ite_eq_right raised]; rfl

def port (a : Attempt) : Flow.FromPlan.Port State :=
  target (hooks a) (create a) (a.ctor = .array)

theorem models (a : Attempt) : Flow.FromPlan.Models (port a) (ops a) :=
  Flow.FromPlan.models (hooks a) (create a) (a.ctor = .array) (construct a) (construct_effect a)

def run (a : Attempt) := attempt (port a) a.context (ops a) 40 (initial a)

theorem run_iff : Runs machine (run a) () z () ↔ a.run = some z :=
  Flow.FromPlan.attempt_iff (models a)

end JsProof.Test262.IteratorCopyComposition
