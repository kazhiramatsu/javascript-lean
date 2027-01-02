import JModelProxyInspectAttributes

/-! The expected descriptor is evaluated in the entry state.
The second own lookup checks existence only. Every field compares
with the original descriptor and observes the live heap in order. -/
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

def seq (x y : Command Memory) : Command Memory := x.bind fun _ => y

theorem seq_eq {x y : Command Memory} {a : Option (Heap Memory)}
    {f : Heap Memory → Option (Heap Memory)}
    (left : effect x h = a.map receipt) (right : ∀ u, effect y u = (f u).map receipt) :
    effect (seq x y) h = (a >>= f).map receipt := by
  rw [seq,sequence,left]
  cases a with
  | none => rfl
  | some u => exact right u

def fields (m : Model) (id : ObjectId) (k : Key) (d : Descriptor)
    (fs : Fields) : Command Memory :=
  seq (valueCheck m id k d fs.value) <|
  seq (enumerated m id k d fs.enumerable) <|
  seq (written m id k d fs.writable) (removed m id k d fs.configurable)

theorem fields_eq (m id k d fs h) :
    effect (fields m id k d fs) h = (do
      let b ← Test262.ProxyInspect.valueCheck m h id k d fs.value
      let c ← Test262.ProxyInspect.enumCheck m b id k d fs.enumerable
      let e ← Test262.ProxyInspect.writeCheck m c id k d fs.writable
      Test262.ProxyInspect.configCheck m e id k d fs.configurable).map receipt :=
  seq_eq (value_eq m id k d _ _) fun _ =>
    seq_eq (enum_eq m id k d _ _) fun _ =>
      seq_eq (written_eq m id k d _ _) (removed_eq m id k d _)

def verify (m : Model) (id : ObjectId) (k : Key) (probe : Probe) : Command Memory :=
  .read fun h =>
    let expected := probe.expected m h
    (own m id k).bind fun d =>
      match d,expected with
      | none,none => .done ()
      | some old,some fs =>
        (own m id k).bind fun
          | none => .blocked "missing property"
          | some _ => fields m id k old fs
      | _,_ => .blocked "unexpected presence"

theorem verify_eq (m id k probe h) :
    effect (verify m id k probe) h =
      (Test262.ProxyInspect.verifyProperty m h id k probe).map receipt := by
  rw [verify,effect,sequence,own_eq]
  unfold Test262.ProxyInspect.verifyProperty
  dsimp only
  cases Test262.ProxyInspect.own m h id k with
  | none => rfl
  | some pair =>
    obtain ⟨d,u⟩ := pair
    cases d with
    | none => cases probe.expected m h <;> rfl
    | some old =>
      cases probe.expected m h with
      | none => rfl
      | some fs =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [sequence,own_eq]
        cases Test262.ProxyInspect.own m u id k with
        | none => rfl
        | some pair =>
          obtain ⟨e,a⟩ := pair
          cases e with
          | none => rfl
          | some => exact fields_eq _ _ _ _ _ _

def notWritable (m : Model) (k : Key) : Command Memory :=
  (own m targetId k).bind fun
    | none => .blocked "missing property"
    | some d => written m targetId k d (some false)

theorem negative_eq (m k h) :
    effect (notWritable m k) h =
      (Test262.ProxyInspect.verifyNotWritable m h k).map receipt := by
  rw [notWritable,sequence,own_eq]
  unfold Test262.ProxyInspect.verifyNotWritable
  cases Test262.ProxyInspect.own m h targetId k with
  | none => rfl
  | some pair =>
    obtain ⟨d,t⟩ := pair
    cases d with
    | none => rfl
    | some => exact written_eq _ _ _ _ _ _

end JsProof.JSCert.Registered.InspectTarget
