import FlowClassOrdinaryLookup

/-! Data properties and missing getters are inert. A callable getter
    receives the original receiver and keeps every heap effect. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.OrdinaryAccess
open Objects (Heap Object ObjectId Key Descriptor Found Value Calls Outcome Completion)
open Effect (Implements)
open ObjectEffect (Code)

variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {fire : Dispatcher S Q R} {call : Calls S}

def read (fire : Dispatcher S Q R) (receiver : Objects.Value) :
    Option Descriptor → Code S Q R Objects.Value
  | none => .done (.normal .undef)
  | some (.data v ..) => .done (.normal v)
  | some (.accessor none ..) => .done (.normal .undef)
  | some (.accessor (some id) ..) => fire id receiver []

theorem read_iff (ok : Dispatches sys fire call) (receiver d) :
    Implements sys (read fire receiver d)
      (fun h => some (Objects.readDescriptor call h receiver d)) := by
  cases d with
  | none => exact Implements.done _
  | some desc =>
    cases desc with
    | data => exact Implements.done _
    | accessor id =>
      cases id with
      | none => exact Implements.done _
      | some fn => exact ok fn receiver []

def get (fire : Dispatcher S Q R) (base : ObjectId) (key : Key)
    (receiver : Objects.Value) (fuel : Nat) : Code S Q R Objects.Value :=
  (lookup base key fuel).bind fun hit => read fire receiver (hit.map Found.descriptor)

theorem get_iff (ok : Dispatches sys fire call) (base key receiver fuel) :
    Implements sys (get fire base key receiver fuel)
      (fun h => Objects.get call h base key receiver fuel) := by
  intro h out t
  rw [get,after_lookup (k := read fire receiver)
    (f := fun d h => some (Objects.readDescriptor call h receiver d)) _ _ _ (read_iff ok receiver)]
  dsimp only [Objects.get]
  cases Objects.search h base key fuel <;> rfl

theorem reads_getter {h t : Heap S} {base key receiver fuel owner fn setter e c out}
    (found : Objects.search h base key fuel =
      some (some ⟨owner,.accessor (some fn) setter e c⟩)) :
    Runs sys (get fire base key receiver fuel) h out t ↔
      Runs sys (fire fn receiver []) h out t := by
  rw [get,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    obtain ⟨hit,rfl⟩ := unchanged.mp first
    cases Option.some.inj (found.symm.trans hit)
    exact last
  · exact fun ran => ⟨_,_,unchanged.mpr ⟨found,rfl⟩,ran⟩

end JsProof.Flow.OrdinaryAccess
