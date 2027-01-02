import JModelProxyInspectMethods

/-! Writability is determined by a second read. A normal false on
the initial assignment is permitted. Restoration on a matching read
requires a successful write of the original value. -/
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
open Test262.ProxyInspect (trial)

def write (m : Model) (id : ObjectId) (k : Key) (v : V) : Plan Bool :=
  successes (ProxyCommit.write (ops m) methods 3 3 id k v id)

theorem write_iff {v b} :
    Runs machine (write m id k v) h b t ↔
      Objects.Proxies.Forward.Mutations.Written (ops m) 3 3 id k v h id (.normal b,t) :=
  ProxyTransit.succeeded.trans ((ProxyCommit.write_iff (models m) 3 3 id k v id).trans
    Objects.Proxies.Forward.Mutations.write_iff)

theorem write_eq (m id k v h) :
    effect (write m id k v) h = (do
      let (.normal b,t) ← Objects.Proxies.Forward.Mutations.write (ops m) 3 3 id k v h id | none
      return (b,t)) := by
  rw [write,successes,sequence,effect_of_implements (ProxyCommit.write_iff (models m) 3 3 id k v id)]
  cases Objects.Proxies.Forward.Mutations.write (ops m) 3 3 id k v h id with
  | none => rfl
  | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

def restore (m : Model) (id : ObjectId) (k : Key) (old : V) : Plan Bool :=
  (write m id k old).bind fun success => insist success (.done true)

theorem restore_eq (m id k old h) :
    effect (restore m id k old) h = (do
      let (.normal true,t) ← Objects.Proxies.Forward.Mutations.write (ops m) 3 3 id k old h id | none
      return (true,t)) := by
  rw [restore,sequence,write_eq]
  cases Objects.Proxies.Forward.Mutations.write (ops m) 3 3 id k old h id with
  | none => rfl
  | some pair =>
    obtain ⟨c,t⟩ := pair
    cases c with
    | throwValue | typeError => rfl
    | normal b => cases b <;> rfl

def reread (m : Model) (id : ObjectId) (k : Key) (old proposed : V) : Plan Bool :=
  (read m id k).bind fun actual =>
    if Test262.Properties.same actual proposed then restore m id k old else .done false

theorem reread_eq (m id k old proposed h) :
    effect (reread m id k old proposed) h = (do
      let (seen,u) ← Test262.ProxyInspect.read m h id k
      if Test262.Properties.same seen proposed then
        let (.normal true,t) ← Objects.Proxies.Forward.Mutations.write (ops m) 3 3 id k old u id | none
        return (true,t)
      return (false,u)) := by
  rw [reread,sequence,read_eq]
  cases Test262.ProxyInspect.read m h id k with
  | none => rfl
  | some pair =>
    obtain ⟨actual,u⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases Test262.Properties.same actual proposed
    · rfl
    · exact restore_eq _ _ _ _ _

def tryValue (m : Model) (id : ObjectId) (k : Key) (old proposed : V) : Plan Bool :=
  (write m id k proposed).bind fun _ => reread m id k old proposed

theorem try_eq (m id k old proposed h) :
    effect (tryValue m id k old proposed) h =
      (Test262.ProxyInspect.attempt m id k proposed h >>= fun t => effect (reread m id k old proposed) t) := by
  rw [tryValue,sequence,write_eq]
  unfold Test262.ProxyInspect.attempt
  cases Objects.Proxies.Forward.Mutations.write (ops m) 3 3 id k proposed h id with
  | none => rfl
  | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

end JsProof.JSCert.Registered.InspectTarget
