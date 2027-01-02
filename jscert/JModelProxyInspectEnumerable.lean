import JModelProxyInspectMethods

/-! Enumeration first fetches the string-key list, then performs up
to three descriptor operations. Each operation starts in the heap
left by the previous one. A missing key performs no descriptor probe. -/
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

def final (m : Model) (id : ObjectId) (k : Key) : Plan Bool :=
  (own m id k).bind fun d => .done (d.any Descriptor.enumerable)

def again (m : Model) (id : ObjectId) (k : Key) : Plan Bool :=
  (own m id k).bind fun d =>
    if d.isNone then .done false else final m id k

def visible (m : Model) (id : ObjectId) (k : Key) : Plan Bool :=
  (own m id k).bind fun d =>
    if !(d.any Descriptor.enumerable) then .done false else again m id k

def enumerate (m : Model) (id : ObjectId) (k : Key) : Plan Bool :=
  match k with
  | .symbol _ => .blocked "symbol omitted by enumeration"
  | .string _ => (successes (keys id)).bind fun ks =>
    if !ks.contains k then .done false else visible m id k

theorem final_eq (m id k h) :
    effect (final m id k) h = (do
      let (d,t) ← Test262.ProxyInspect.own m h id k
      return (d.any Descriptor.enumerable,t)) := by
  rw [final,sequence,own_eq]
  rfl

theorem again_eq (m id k h) :
    effect (again m id k) h = (do
      let (d,u) ← Test262.ProxyInspect.own m h id k
      if d.isNone then return (false,u)
      let (last,t) ← Test262.ProxyInspect.own m u id k
      return (last.any Descriptor.enumerable,t)) := by
  rw [again,sequence,own_eq]
  cases Test262.ProxyInspect.own m h id k with
  | none => rfl
  | some pair =>
    obtain ⟨d,u⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases d.isNone
    · exact final_eq _ _ _ _
    · rfl

theorem visible_eq (m id k h) :
    effect (visible m id k) h = (do
      let (d,u) ← Test262.ProxyInspect.own m h id k
      if !(d.any Descriptor.enumerable) then return (false,u)
      let (e,v) ← Test262.ProxyInspect.own m u id k
      if e.isNone then return (false,v)
      let (last,t) ← Test262.ProxyInspect.own m v id k
      return (last.any Descriptor.enumerable,t)) := by
  rw [visible,sequence,own_eq]
  cases Test262.ProxyInspect.own m h id k with
  | none => rfl
  | some pair =>
    obtain ⟨d,u⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases d.any Descriptor.enumerable
    · rfl
    · exact again_eq _ _ _ _

theorem enumerate_eq (m id k h) :
    effect (enumerate m id k) h = Test262.ProxyInspect.enumerable m h id k := by
  cases k with
  | symbol => rfl
  | string name =>
    rw [enumerate,sequence,successes,sequence,keys_eq]
    unfold Test262.ProxyInspect.enumerable
    dsimp only
    cases Test262.ProxyInspect.keys h id with
    | none => rfl
    | some pair =>
      obtain ⟨c,t⟩ := pair
      cases c with
      | typeError | throwValue => rfl
      | normal ks =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
        cases ks.contains (.string name)
        · rfl
        · exact visible_eq _ _ _ _

end JsProof.JSCert.Registered.InspectTarget
