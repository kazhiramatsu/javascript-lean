import Test262IntlFallbackSymbols
import ObjectEnumerateOrdinary
import ObjectArrayDenseForEach

/-!
Object.getOwnPropertySymbols returns the single non-enumerable own
symbol. Run the actual some and find callback machines on the dense
one-element array. The callback compares the parsed symbol description
by value. No reliance on symbol enumeration of inherited properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFallback
open Values Objects


open Intl.Legacy (Family)
open IntlLegacy (receiverId receiverValue poison)
open GeneratorMeta (Store)
open ArrayCallback (indexValue boolean)
open ArrayCallback.Dense (base event)

def arrayProto : ObjectId := 18
def listId : ObjectId := 19
def callbackId : ObjectId := 20
def service (f : Family) (r : Realm) :=
  ((result r f).allocate (Arrays.build (some 0) 0 [])).2
def factory : Arrays.Factory Unit := ⟨some arrayProto,fun _ _ => ()⟩
def enumOps := Enumerate.ordinary factory poison (fun _ _ => none)
def Realm.symbol (r : Realm) := Objects.Value.symbol r.id
def listed (f : Family) (r : Realm) :=
  ((service f r).allocate (Arrays.build (some arrayProto) 1 [some r.symbol])).2
def enumeration (f : Family) (r : Realm) : Enumerate.Trace Unit :=
  ⟨.normal listId,listed f r,[.effect (.keys receiverId (.normal [r.key])),.array [r.symbol] listId]⟩

theorem fetched (f : Family) (r : Realm) :
    Enumerate.Enumerates enumOps (service f r) .symbols receiverValue (enumeration f r) := by
  apply Enumerate.run_iff.mp
  have parent := Heap.allocate_preserves (chained f r).parent (Arrays.build (some 0) 0 [])
  rw [enumOps,service,receiverValue,Enumerate.symbols parent]
  all_goals rfl

def observed (f : Family) (r : Realm) :=
  ((listed f r).allocate IntlConstruction.plain).2

def ops (r : Realm) (name : Text) : ArrayCallback.Ops Unit where
  base := base poison
  callable _ v := decide (v = .object callbackId)
  invoke h req := do
    guard (req.callback = .object callbackId)
    guard (req.args = [r.symbol,indexValue 0,.object listId])
    return (.normal (boolean (decide (r.describe r.id = some name))),h)
  allocate := fun _ _ _ => none
  create := fun _ _ _ _ => none

def visit (f : Family) (r : Realm) (m : ArrayCallback.Method) (v : Objects.Value) :=
  ArrayCallback.Executes (ops r description) (observed f r) ⟨m,.object listId,.object callbackId,none⟩
    ⟨.normal v,observed f r,[event listId callbackId 0 r.symbol]⟩

structure FoundSymbol (f : Family) (r : Realm) : Prop where
  keys : (linked r).ownKeys = [r.key]
  enumeration : Enumerate.Enumerates enumOps (service f r) .symbols receiverValue (enumeration f r)
  matchText : r.describe r.id = some description
  someTest : visit f r .someOf (boolean true)
  findTest : visit f r .find r.symbol
  defined : r.symbol ≠ Objects.Value.undef

theorem found (f : Family) (r : Realm) : FoundSymbol f r := by
  refine ⟨by cases r <;> rfl,fetched f r,by cases r <;> kernel_rfl,?_,?_,fun bad => by cases bad⟩
  · exact (ArrayCallback.run_iff (fuel:=1)).mp (by cases f <;> cases r <;> kernel_rfl) |>.1
  · exact (ArrayCallback.run_iff (fuel:=1)).mp (by cases f <;> cases r <;> kernel_rfl) |>.1

end JsProof.Test262.IntlFallback
