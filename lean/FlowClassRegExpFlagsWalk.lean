import FlowClassToPrimitive
import FlowClassOrdinaryGet
import ObjectRegExpFlagsThrough
import ObjectRegExpFlagsAccess

/-! Each flag lookup uses the original receiver. The tail runs on the
    first lookup's returned heap only after normal completion. A reader
    can supply ordinary, proxy or other getter instructions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.FlagSchedule
open Objects
open Values (Text)
open ObjectEffect (Code next chain)
open Effect (Implements)
open OrdinaryAccess (Dispatcher Dispatches)
open RegExpFlags (Flag prepend order)
open RegExpFlags.Through (Reader)
variable {S Q R : Type} {sys : System (Heap S) Q R}

abbrev Getter (S Q R : Type) := ObjectId → Key → Objects.Value → Code S Q R Objects.Value

def Models (sys : System (Heap S) Q R) (get : Getter S Q R) (read : Reader S) :=
  ∀ i k r, Implements sys (get i k r) (fun h => read h i k r)

variable {get : Getter S Q R} {read : Reader S}

def walk (get : Getter S Q R) (i : ObjectId) : List Flag → Code S Q R Text
  | [] => .done (.normal [])
  | f :: fs => next (get i f.key (.object i)) fun v =>
      Coercion.transform (walk get i fs) (Outcome.map (prepend f (Properties.truthy v)))

theorem walk_iff (ok : Models sys get read) (i fs) :
    Implements sys (walk get i fs) (RegExpFlags.Through.walk read i fs) := by
  induction fs with
  | nil => exact Implements.done _
  | cons f fs ih =>
    rw [walk]
    exact chain (ok i f.key (.object i))
      (g := fun v t => (RegExpFlags.Through.walk read i fs t).map
        (Outcome.map (prepend f (Properties.truthy v))))
      (fun v => ObjectEffect.map ih (Outcome.map (prepend f (Properties.truthy v))))

theorem visited (ok : Models sys get read) {i fs h result t} :
    Runs sys (walk get i fs) h result t ↔
      RegExpFlags.Through.Visited read i fs h (result,t) :=
  (walk_iff ok i fs).trans
    ⟨RegExpFlags.Through.exactWalk,RegExpFlags.Through.Visited.replay⟩

variable {fire : Dispatcher S Q R} {call : Calls S}

def ordinary (fire : Dispatcher S Q R) (fuel : Nat) : Getter S Q R :=
  fun i k v => OrdinaryAccess.get fire i k v fuel

theorem collect_iff (ok : Dispatches sys fire call) (i fuel fs) :
    Implements sys (walk (ordinary fire fuel) i fs) (RegExpFlags.collect call i fuel fs) := by
  intro h out t
  rw [← RegExpFlags.Through.ordinary]
  exact walk_iff (get := ordinary fire fuel) (sys := sys)
    (read := fun h j k r => Objects.get call h j k r fuel)
    (fun j k r => OrdinaryAccess.get_iff ok j k r fuel) i fs

end JsProof.Flow.FlagSchedule
