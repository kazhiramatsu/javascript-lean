import FlowAnnexIterationPull
import FlowClassOrdinarySet
import FlowLinearComponent
import FlowLinearOptional
import Test262ErrorFamilyAllocation

/-!
The sparse Error realm has constructor bindings and local variables.
Prototype reads use the ordinary lookup plan, with the same twelve-node
limit as the original data-only search. A successful read supplies an
ordinary Get derivation for any accessor dispatcher.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorFamilyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ErrorFamily (World Family Role Message Term Expect Helpers Command Event)
open GeneratorMeta (V key str flag fn link)
open Objects (ObjectId Descriptor Key)
open Values (Text)
variable {s t : World} {i : ObjectId} {x : String} {v : V} {m : Message}

def heap : Projection (Objects.Heap Unit) World :=
  projection World.heap (fun w h => {w with heap := h})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

theorem feed {A B : Type} {w : World} {p : Code World A} {out : Option A}
    {k : A → Code World B} {f : A → Option (B × World)}
    (h : effect p w = out.map fun a => (a,w))
    (next : ∀ a, effect (k a) w = f a) :
    effect (p.bind k) w = (out >>= f) := by
  rw [sequence,h]
  cases out with
  | none => rfl
  | some a => exact next a

def findName (name : String) : Code World V := .read fun h => fetch (h.read name) .done

theorem findName_eq (name : String) (h : World) :
    effect (findName name) h = (h.read name).map (fun a => (a,h)) := by
  rw [findName,effect]; cases h.read name <;> rfl

def register (name : String) (value : V) : Code World Unit := .read fun h =>
  insist (h.read name).isNone <| .write {h with vars := (name,value)::h.vars} (.done ())

theorem register_eq (name : String) (value : V) (h : World) :
    store (register name value) h = h.bind name value := by
  rw [register,store,effect,World.bind]
  cases (h.read name).isNone <;> rfl

def data (obj : ObjectId) (k : Key) : Code World V :=
  (heap.lift id (Flow.OrdinaryAccess.lookup obj k 12)).bind fun
    | some ⟨_,.data value _ _ _⟩ => .done value
    | _ => .blocked "expected a data property"

theorem data_eq (obj : ObjectId) (k : Key) (h : World) :
    effect (data obj k) h = (h.data obj k).map fun a => (a,h) := by
  rw [data,sequence,lift_eq,implementation_eq (Flow.OrdinaryAccess.lookup_iff ..),
    World.data,GeneratorMeta.World.data]
  dsimp only [heap,projection]
  cases Objects.search h.heap obj k 12 with
  | none => rfl
  | some out =>
    rcases out with _|⟨_,d⟩
    · rfl
    · cases d <;> rfl

theorem data_get {k : Key} (ok : Trace (data i k) s v t) (call : Objects.Calls Unit) :
    Objects.Get call s.heap i k (.object i) 12 (.normal v,t.heap) ∧ s = t := by
  rw [Trace,trace_iff,data_eq] at ok
  cases found : s.data i k with
  | none => rw [found] at ok; cases ok
  | some a =>
    rw [found,Option.map_some] at ok
    cases ok
    exact ⟨ErrorFamily.data_get found call,rfl⟩

def prototype (obj : ObjectId) : Code World ObjectId :=
  (data obj (key "prototype")).bind fun
    | .object p => .done p
    | _ => .blocked "constructor prototype must be an object"

theorem prototype_eq (obj : ObjectId) (h : World) :
    effect (prototype obj) h = (h.proto obj).map fun a => (a,h) := by
  rw [prototype,sequence,data_eq,World.proto]
  cases h.data obj (key "prototype") with
  | none => rfl
  | some a => cases a <;> rfl

end JsProof.Test262.ErrorFamilyComposition
