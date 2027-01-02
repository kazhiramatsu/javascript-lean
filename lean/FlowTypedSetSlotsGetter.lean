import FlowTypedSetSlotsDispatch
import Test262TypedSetSlotsGetter

/-! The installed getter is reachable in the ordinary-object control.
Validation and descriptor installation are separate machine steps. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSlotsComposition
open TypedSetSlots
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (rawOps remote End)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open ByteConversions (Column atIndex)
variable {h t : Bytes} {a b : Witness} {i j n m : Nat} {v : V} {le : Bool}
  {xs ys : Column} {f : Factory} {e : Element} {p : TypedSetSlots.Program}
open TypedStaticStore (record)
open TypedSetCopy (fresh merge slots load Pair)
open Flow.TypedTransfer (standard standard_models Models Execution execution_iff)
open Objects (Object)
open Objects.Properties (Fields Applied define define_iff validate install)
open TypedCallbackLength (ownBase)
open GeneratorMeta (key num)
variable {o u : Object} {k : Objects.Key} {d : Fields} {byte : Bool}

def put (k : Objects.Key) (d : Fields) : Code Object Unit :=
  .read fun o => fetch (validate o.extensible (o.own k) d) fun next =>
    .write (install o k next) (.done ())

theorem put_iff : Trace (put k d) o () u ↔ Applied o k d u := by
  rw [Trace,Flow.Linear.store_trace,← define_iff,put,
    Flow.Linear.store_read,Flow.Linear.store_fetch,define]
  cases validate o.extensible (o.own k) d <;> exact Iff.rfl

def Installed (e : Element) (byte : Bool) (answer : Nat) :=
  TypedArrayIndex.Classified (name byte) .ordinary ∧
  Trace (put (name byte) desc) (group byte) () (current byte) ∧
  Trace (put (name byte) desc) (concrete e byte) () (held (concrete e byte) byte) ∧
  Trace (put (name byte) desc) (held (concrete e byte) byte) () (held (concrete e byte) byte) ∧
  Trace (put (name byte) desc) (ownBase e) () (held (ownBase e) byte) ∧
  (∀ n, TypedIntrinsic.Read (counted answer) (control e byte n) 0 (name byte) 1
    (.normal (num answer)) (control e byte (n+1))) ∧
  ∀ o t, Trace (put (name byte) desc) o () t → t.prototype = o.prototype ∧
    t.own (key "set") = o.own (key "set") ∧ t.own (key "buffer") = o.own (key "buffer")

theorem installed_iff : Installed e byte n ↔ Installation e byte n := by
  rw [Installed,put_iff,put_iff,put_iff,put_iff]
  constructor
  · rintro ⟨k,a,b,c,d,get,keep⟩
    exact ⟨k,a,b,c,d,fun i => TypedIntrinsic.trace_iff.mp (get i),
      fun o t run => keep o t (put_iff.mpr run)⟩
  · intro ok
    exact ⟨ok.ordinary,ok.common,ok.first,ok.repeatable,ok.instanceSite,
      fun i => TypedIntrinsic.trace_iff.mpr (ok.reachable i),
      fun o t run => ok.unchanged o t (put_iff.mp run)⟩

end JsProof.Test262.TypedSetSlotsComposition
