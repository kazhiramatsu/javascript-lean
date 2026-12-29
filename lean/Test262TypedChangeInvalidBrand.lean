import Test262TypedChangeInvalidRead
import Test262TypedArrayLinks

/-!
Both control paths resolve the original typed method. The borrowed
call does not box its receiver, and a missing comparator is accepted.
An allocated, empty Uint8Array is a live control. Its prototype is an
ordinary object without the typed slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeInvalid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Capacity)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout target firstId secondId)
open TypedArraySetup (Request)
open KeyedTable.Read (Reader take text datum)
open Assignments (ascii)
open TypedCallback.Read (family binding nat)
open TypedArrayBrands (Entry resolve enter)
open TypedArrayFamily (address projection)
open TypedArrayStates (bufferId)
open TypedArrays (read)

def Method.entry : Method → Entry
  | .sort => ⟨30,.prototype,"toSorted",1,.comparator⟩
  | .reverse => ⟨29,.prototype,"toReversed",0,.validate⟩
  | .replace => ⟨33,.prototype,"with",2,.validate⟩

def Method.args : Method → List V
  | .replace => [.primitive (.number .posZero),.primitive (.number .posZero)]
  | _ => []

theorem installed (m : Method) : resolve .prototype m.name = some m.entry := by
  cases m <;> rfl

def layout : Layout := ⟨.uint8,0,some 0⟩
def realm := layout.store (.live 0)

def Receiver.value : Receiver → V
  | .scalar d => .primitive d
  | .array => .object firstId
  | .plain => .object secondId
  | .symbol => .symbol 0
  | .prototype => .object (address .prototype .uint8)
  | .actual => target

def Receiver.invalid : Receiver → Bool
  | .actual => false
  | _ => true

theorem unbranded (r : Receiver) (ok : r.invalid = true) :
    read realm.slots r.value = none := by
  cases r <;> first | rfl | cases ok

def call (m : Method) (v : V) :=
  TypedArrayBrands.call realm (.object m.entry.id) v m.args

theorem invoked (m : Method) (v : V) :
    call m v = TypedArrayBrands.checkReceiver realm v := by
  have found := installed m
  rw [call,TypedArrayBrands.call,(TypedArrayBrands.method_flags realm found).1]
  dsimp only [Bool.not_true,Bool.false_eq_true,ite_false,Bind.bind,Option.bind]
  rw [TypedArrayBrands.method_node realm found]
  cases m <;> rfl

theorem rejects (m : Method) {v : V} (absent : read realm.slots v = none) :
    call m v = some (.fail .slot) :=
  (invoked m v).trans (TypedArrayBrands.rejected_slot.mpr absent)

theorem accepts_empty (m : Method) :
    call m Receiver.actual.value = none ∧
    call m Receiver.prototype.value = some (.fail .slot) := by
  rw [invoked m Receiver.actual.value]
  exact ⟨rfl,rejects m (unbranded .prototype rfl)⟩
end JsProof.Test262.TypedChangeInvalid
