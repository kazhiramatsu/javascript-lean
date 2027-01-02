import FlowEvalPreflightInstall
import Test262EvalPreflightEffects

/-!
Catching an error stores the exact thrown object and rereads the
descriptor. Reporting checks the prototype walk and the constructor
link independently. A failed check never reaches its continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalPreflightComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Objects (Object Descriptor)
open EvalPreflight (Scope Body Shell Destination Verdict ErrorKind Scenario State)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store declare declare_eq)
variable {s t u : State} {g h : Object} {caller direct strict : Bool} {sc : Scope} {p : Scenario}
  {d : Destination} {error : ErrorKind} {b : Body} {c : EvalResult.Completion} {v : V}


def mark (x : String) (v : V) : Code Object Unit :=
  (EvalObject.put (key x) v).bind fun _ => .read fun g =>
    require (g.own (key x) = some (.data v true true false)) (.done ())

theorem mark_eq (s : State) (x : String) (v : V) :
    store (mark x v) s.globalObj = EvalPreflight.mark s x v := by
  rw [mark,EvalPreflight.mark]
  apply store_after (EvalObject.put_eq ..)
  intro g
  rw [store_read,store_require];rfl

def inspect (e : ErrorKind) (v : V) (t : State) : Code Object Bool :=
  match v with
  | .object i =>
    fetch (t.world.instanceTest v e.ctor) fun yes =>
      .read fun _ => fetch (t.world.data i (key "constructor")) fun ctor =>
        .done (yes && decide (ctor = .object e.ctor))
  | _ => .blocked "exception must be an object"

theorem inspect_eq (e : ErrorKind) (v : V) (t : State) (g : Object) :
    effect (inspect e v t) g = (EvalPreflight.details e v t).map fun x => (x,g) := by
  cases v with
  | object i =>
    rw [inspect,EvalPreflight.details]
    cases t.world.instanceTest (.object i) e.ctor <;>
      cases t.world.data i (key "constructor") <;> rfl
  | _ => rfl

def report (e : ErrorKind) (v : V) (t : State) (k : Code Object Unit) :=
  (inspect e v t).bind fun yes => insist yes k

theorem report_eq (e : ErrorKind) (v : V) (t : State) (k : Code Object Unit) (g : Object) :
    store (report e v t k) g =
      (EvalPreflight.reported t v e >>= fun _ => store k g) := by
  rw [report,store_bind,inspect_eq,EvalPreflight.reported]
  cases EvalPreflight.details e v t with
  | none => rfl
  | some yes => cases yes <;> rfl

def unpublished (direct : Bool) : Code Object Unit :=
  .read fun g =>
    if direct then require (g.own (key "shouldNotBeDefined") = none) (.done ())
    else require (g.own (key "shouldNotBeDefined1") = none) <|
      require (g.own (key "shouldNotBeDefined2") = none) (.done ())

theorem unpublished_eq (direct : Bool) (g : Object) :
    store (unpublished direct) g = (do
      if direct then guard (g.own (key "shouldNotBeDefined") = none)
      else do
        guard (g.own (key "shouldNotBeDefined1") = none)
        guard (g.own (key "shouldNotBeDefined2") = none)
      pure g) := by
  rw [unpublished,store_read]
  cases direct with
  | true =>
    rw [ite_eq_left rfl,store_require]
    rfl
  | false =>
    rw [ite_eq_right Bool.false_ne_true,store_require]
    apply continue_eq
    intro _
    rw [store_require];rfl

end JsProof.Test262.EvalPreflightComposition
