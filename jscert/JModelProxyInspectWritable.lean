import JModelProxyInspectTrial

/-! A successful restoration provides both reads, the trial, the
intermediate write and the restoring write on their exact heaps. -/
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

def writable (m : Model) (id : ObjectId) (k : Key) : Plan Bool :=
  (own m id k).bind fun
    | none => .blocked "missing property for writability probe"
    | some _ => (read m id k).bind fun old =>
      fetch (trial m k old) (tryValue m id k old)

theorem writable_eq (m id k h) :
    effect (writable m id k) h = Test262.ProxyInspect.writable m id k h := by
  rw [writable,sequence,own_eq]
  unfold Test262.ProxyInspect.writable
  cases Test262.ProxyInspect.own m h id k with
  | none => rfl
  | some pair =>
    obtain ⟨d,a⟩ := pair
    cases d with
    | none => rfl
    | some desc =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,read_eq]
      cases Test262.ProxyInspect.read m a id k with
      | none => rfl
      | some pair =>
        obtain ⟨old,b⟩ := pair
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [Flow.Linear.lookup]
        cases trial m k old with
        | none => rfl
        | some proposed =>
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          rw [try_eq]
          cases Test262.ProxyInspect.attempt m id k proposed b with
          | none => rfl
          | some changed => exact reread_eq _ _ _ _ _ _

def Restoration (m : Model) (id : ObjectId) (k : Key) (h t : Heap Memory) :=
  ∃ d a old b proposed changed u bit,
    Runs machine (own m id k) h (some d) a ∧ Runs machine (read m id k) a old b ∧
    trial m k old = some proposed ∧ Runs machine (write m id k proposed) b bit changed ∧
    Runs machine (read m id k) changed proposed u ∧ Runs machine (write m id k old) u true t

theorem restored :
    Runs machine (writable m id k) h true t ↔ Restoration m id k h t := by
  constructor
  · intro run
    rw [runs_iff,writable_eq] at run
    obtain ⟨d,a,old,b,value,changed,u,first,initial,ok,⟨bit,set⟩,seen,back⟩ :=
      Test262.ProxyInspect.restored run
    exact ⟨d,a,old,b,value,changed,u,bit,own_iff.mpr first,
      runs_iff.mpr ((read_eq _ _ _ _).trans initial),ok,write_iff.mpr set,
      runs_iff.mpr ((read_eq _ _ _ _).trans seen),write_iff.mpr back⟩
  · rintro ⟨d,a,old,b,value,changed,u,bit,first,initial,ok,set,seen,back⟩
    refine Runs.bind_iff.mpr ⟨_,_,first,Runs.bind_iff.mpr ⟨_,_,initial,?_⟩⟩
    rw [ok]
    refine Runs.bind_iff.mpr ⟨_,_,set,Runs.bind_iff.mpr ⟨_,_,seen,?_⟩⟩
    rw [(Test262.Properties.same_iff value value).mpr rfl]
    exact Runs.bind_iff.mpr ⟨_,_,back,.done⟩

end JsProof.JSCert.Registered.InspectTarget
