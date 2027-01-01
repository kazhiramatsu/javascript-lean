import FlowObjectEffect
import ObjectAccess

/-! Ordinary [[Get]] and [[Set]] walk the prototype chain without
    invoking user code. An absent binding and a missing heap object
    have different exits. The receiver belongs to the next operation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.OrdinaryAccess
open Objects (Heap Object ObjectId Key Descriptor Found Value Calls Outcome Completion)
open Effect (Implements)
open ObjectEffect (Code)

variable {S Q R : Type} {sys : System (Heap S) Q R}

abbrev Dispatcher (S Q R : Type) :=
  ObjectId → Objects.Value → List Objects.Value → Code S Q R Objects.Value

def Dispatches (sys : System (Heap S) Q R) (fire : Dispatcher S Q R) (call : Calls S) : Prop :=
  ∀ id receiver args, Implements sys (fire id receiver args)
    (fun h => some (call id receiver args h))

def lookup (base : ObjectId) (key : Key) : Nat → Plan (Heap S) Q R (Option Found)
  | 0 => .blocked "prototype search budget exhausted"
  | fuel + 1 => .read fun h =>
    match h.node base with
    | none => .blocked "missing object"
    | some obj =>
      match obj.own key with
      | some desc => .done (some ⟨base,desc⟩)
      | none =>
        match obj.prototype with
        | none => .done none
        | some parent => lookup parent key fuel

theorem lookup_iff (base key fuel) :
    Implements sys (lookup base key fuel)
      (fun h => (Objects.search h base key fuel).map fun hit => (hit,h)) := by
  induction fuel generalizing base with
  | zero => exact Implements.blocked _
  | succ fuel ih =>
    intro h hit t
    dsimp only [lookup,Objects.search]
    rw [Runs.read_iff]
    cases h.node base with
    | none => exact Implements.blocked _
    | some obj =>
      dsimp only
      cases obj.own key with
      | some => exact Implements.done _
      | none =>
        dsimp only
        cases obj.prototype with
        | none => exact Implements.done _
        | some parent => exact ih parent

theorem unchanged {h t : Heap S} {base k fuel hit} :
    Runs sys (lookup base k fuel) h hit t ↔
      Objects.search h base k fuel = some hit ∧ h = t := by
  rw [lookup_iff]
  dsimp only
  cases Objects.search h base k fuel with
  | none => exact ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩
  | some found => rw [Option.map_some,Option.some.injEq,Prod.mk.injEq,Option.some.injEq]

theorem after_lookup {A : Type} {k : Option Descriptor → Plan (Heap S) Q R A}
    {f : Option Descriptor → Effect.Step (Heap S) A}
    (base key fuel) (steps : ∀ d, Implements sys (k d) (f d)) :
    Implements sys ((lookup base key fuel).bind fun found => k (found.map Found.descriptor))
      (fun h => (Objects.search h base key fuel).bind fun hit =>
        f (hit.map Found.descriptor) h) := by
  intro h a t
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    obtain ⟨found,rfl⟩ := unchanged.mp first
    dsimp only
    rw [found]
    exact (steps _).mp last
  · dsimp only
    cases found : Objects.search h base key fuel with
    | none => intro bad; cases bad
    | some hit => exact fun ok => ⟨_,_,unchanged.mpr ⟨found,rfl⟩,(steps _).mpr ok⟩

end JsProof.Flow.OrdinaryAccess
