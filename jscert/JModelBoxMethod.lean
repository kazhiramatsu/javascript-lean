import Test262NumberFormat
import FlowClassOrdinaryGet
import FlowClassLinearGuard
import FlowLinearGuard

/-!
Read an inherited data method with the original receiver. The initial
data check restricts the admitted shape. The ordinary Get operation
then runs with the receiver from the call, which may be primitive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.BoxMethod
open Test262 Objects
open CompoundAccess (plain)
open ObjectBox (World State)
open GeneratorMeta (V)
open Flow (Runs)
open Flow.Linear (Code machine require require_iff)
variable {A : Type} {i : ObjectId} {k : Key} {self v : V} {h t : World}

def fire : Flow.OrdinaryAccess.Dispatcher State Empty Empty :=
  fun fn receiver args => Flow.ObjectEffect.lift fun s => some (plain.calls fn receiver args s)

theorem dispatch : Flow.OrdinaryAccess.Dispatches machine fire plain.calls :=
  fun _ _ _ => Flow.ObjectEffect.atomic _

def load (i : ObjectId) (k : Key) (self : V) (v : V) : Code World Unit :=
  .read fun h => require (ObjectBox.read h i k = some v) <|
    (Flow.OrdinaryAccess.get fire i k self h.nodes.length).bind fun
    | .normal answer => require (answer = v) (.done ())
    | _ => .blocked "a data property read must complete normally"

theorem runs (seen : ObjectBox.read h i k = some v) :
    Runs machine (Flow.OrdinaryAccess.get fire i k self h.nodes.length) h (.normal v) h :=
  (Flow.OrdinaryAccess.get_iff dispatch ..).mpr (Objects.get_iff.mp (NumberFormat.same_data seen self))

theorem loaded :
    Runs machine (load i k self v) h () t ↔ ClassBoxed.Data h i k v ∧ h = t := by
  rw [load,Runs.read_iff,require_iff]
  constructor
  · rintro ⟨seen,rest⟩
    have one := Flow.Linear.runs_iff.mp (runs (self := self) seen)
    rw [Flow.Linear.runs_iff,Flow.Linear.sequence,one,Option.bind_eq_bind,Option.bind_some] at rest
    have done : Runs machine (require (v = v) (.done ())) h () t :=
      Flow.Linear.runs_iff.mpr rest
    exact ⟨ClassBoxed.data_iff.mp seen,(Runs.done_iff.mp (require_iff.mp done).2).2⟩
  · rintro ⟨data,rfl⟩
    exact ⟨data.1,Runs.bind_iff.mpr ⟨_,_,runs data.1,require_iff.mpr ⟨rfl,.done⟩⟩⟩

theorem picked {next : Code World A} {a : A} :
    Runs machine ((load i k self v).bind fun _ => next) h a t ↔
      ClassBoxed.Data h i k v ∧ Runs machine next h a t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,got,rest⟩
    obtain ⟨data,rfl⟩ := loaded.mp got
    exact ⟨data,rest⟩
  · rintro ⟨data,rest⟩
    exact ⟨(),h,loaded.mpr ⟨data,rfl⟩,rest⟩

end JsProof.JSCert.Registered.BoxMethod
