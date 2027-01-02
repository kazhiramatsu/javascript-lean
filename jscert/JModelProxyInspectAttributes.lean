import JModelProxyInspectCheck

/-! Both a descriptor field and a live operation must match a
requested Boolean. An accessor cannot satisfy a writable field. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.InspectTarget
open Objects (Heap ObjectId Key Outcome Descriptor)
open Objects.Properties (Fields)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence effect_of_implements insist fetch)
open Flow.Linear.Commands (receipt exact_run)
open Flow.ObjectEffect (lift atomic)
open Test262.GeneratorMeta (num key)
open Test262.ProxyForward (inert trapId targetId handlerId otherId links)
open Test262.ProxyUpdate (Memory)
open Test262.ProxyInspect (Section Model Action Expect Probe ops access Support)
open ProxyTransit (V Code named successes)
open ProxyCommit (Methods Models Stage stage Command expect EndpointAt)
open TransferVM (Walk)
variable {h u t : Heap Memory} {s : Section} {k : Key} {a : Action}
  {m : Model} {id : ObjectId} {want : Expect} {xs ys : List Action}

def requireFlag (actual wanted : Bool) (p : Plan Bool) : Command Memory :=
  if actual = wanted then
    p.bind fun b => if b = wanted then .done () else .blocked "probe mismatch"
  else .blocked "descriptor mismatch"

theorem flag_eq {p : Plan Bool} {result : Option (Bool × Heap Memory)}
    (hit : effect p h = result) (actual wanted : Bool) :
    effect (requireFlag actual wanted p) h = (do
      guard (actual = wanted)
      let (seen,t) ← result
      guard (seen = wanted)
      return t).map receipt := by
  by_cases yes : actual = wanted
  · rw [requireFlag,ite_eq_left yes,sequence,hit,guard,ite_eq_left yes]
    cases result with
    | none => rfl
    | some pair =>
      obtain ⟨seen,t⟩ := pair
      cases seen <;> cases wanted <;> rfl
  · rw [requireFlag,ite_eq_right yes,guard,ite_eq_right yes]
    rfl

def enumerated (m : Model) (id : ObjectId) (k : Key) (d : Descriptor) :
    Option Bool → Command Memory
  | none => .done ()
  | some b => requireFlag d.enumerable b (enumerate m id k)

def written (m : Model) (id : ObjectId) (k : Key) (d : Descriptor) :
    Option Bool → Command Memory
  | none => .done ()
  | some b => match d with
    | .data _ w .. => requireFlag w b (writable m id k)
    | .accessor .. => .blocked "not a data property"

def removed (m : Model) (id : ObjectId) (k : Key) (d : Descriptor) :
    Option Bool → Command Memory
  | none => .done ()
  | some b => requireFlag d.configurable b (configurable m id k)

theorem enum_eq (m id k d b h) :
    effect (enumerated m id k d b) h =
      (Test262.ProxyInspect.enumCheck m h id k d b).map receipt := by
  cases b with
  | none => rfl
  | some wanted => exact flag_eq (enumerate_eq m id k h) d.enumerable wanted

theorem written_eq (m id k d b h) :
    effect (written m id k d b) h =
      (Test262.ProxyInspect.writeCheck m h id k d b).map receipt := by
  cases b with
  | none => rfl
  | some wanted =>
    cases d with
    | accessor => rfl
    | data _ w => exact flag_eq (writable_eq m id k h) w wanted

theorem removed_eq (m id k d b h) :
    effect (removed m id k d b) h =
      (Test262.ProxyInspect.configCheck m h id k d b).map receipt := by
  cases b with
  | none => rfl
  | some wanted => exact flag_eq (config_eq m id k h) d.configurable wanted

end JsProof.JSCert.Registered.InspectTarget
