import JModelIteratorObserverInstall

/-!
Both construction orders preserve all concrete object identities. The late path allocates the log after the target. A shared result exists only when the program compares identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ProxyObserver
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.From (Config Handle)
open Iteration.Helper (Request)
open GeneratorMeta (V key flag ascii)
open IteratorTrace (Memory Cell data root setLocal localValue)
open IteratorPlan (Method staticRead iterProto iterCtor)
open IteratorShape (ordinary fromId functionProto)
open IteratorStream (Source)
open IteratorFrom (initial cfg func returnFn)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assignment.Closing (returnKey)
open IteratorObserver (Setup ops proxy)

open FromClient (allocate)
structure Layout where
  log : ObjectId
  expected : Option ObjectId
  target : ObjectId
  original : ObjectId

def optional (present : Bool) (o : Object) : Code Memory (Option ObjectId) :=
  if present then (allocate o).bind fun i => .done (some i) else .done none

def layout (setup : Setup) (late : Bool) : Code Memory Layout :=
  (optional (!late) IteratorStream.fresh).bind fun early =>
    (optional (match setup.kind with | .identity => true | .fresh => false)
      (IteratorObserver.output setup.output)).bind fun expected =>
      (allocate func).bind fun original =>
        (allocate {prototype := some root,properties :=
          [(returnKey,.fresh (.object original))]}).bind fun target =>
          (match early with
            | some i => Flow.Plan.done i
            | none => allocate IteratorStream.fresh).bind fun log =>
              .done ⟨log,expected,target,original⟩

def realize (setup : Setup) (base : Layout) (replaced : Option ObjectId) : Code Memory Subject :=
  (allocate func).bind fun getFn =>
    (allocate {prototype := some root,properties := [(key "get",.fresh (.object getFn))]}).bind fun handler =>
      (allocate {}).bind fun id =>
        .done ⟨setup,base.log,base.expected,base.target,base.original,replaced,handler,getFn,id⟩

def create (setup : Setup) (late : Bool) : Code Memory Subject :=
  (layout setup late).bind fun base =>
    (replacement setup base.target base.original).bind (realize setup base)

theorem layout_eq (setup : Setup) (late : Bool) (h : Memory) :
    effect (layout setup late) h = some (Id.run do
      let (early,h) := if late then (none,h) else
        let (id,t) := h.allocate IteratorStream.fresh
        (some id,t)
      let (expected,h) := match setup.kind with
        | .identity => let (id,t) := h.allocate (IteratorObserver.output setup.output); (some id,t)
        | .fresh => (none,h)
      let (original,h) := h.allocate func
      let (target,h) := h.allocate {prototype := some root,properties :=
        [(returnKey,.fresh (.object original))]}
      let (log,h) := match early with
        | some i => (i,h)
        | none => h.allocate IteratorStream.fresh
      return (⟨log,expected,target,original⟩,h)) := by
  unfold layout
  cases late <;> cases setup.kind <;> rfl

theorem create_eq (setup : Setup) (late : Bool) (h : Memory) :
    effect (create setup late) h = IteratorObserver.create h setup late := by
  rw [create,sequence,layout_eq]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,replace_eq]
  unfold IteratorObserver.create
  cases late <;> cases setup.kind <;> cases setup.callName <;> rfl

end JsProof.JSCert.Registered.ProxyObserver
