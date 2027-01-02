import Test262TypedChangeInvalid
import FlowTypedArrayBrandDispatch
import FlowTypedSetStoreHistory
import FlowTypedArrayVisits
import FlowLinearIsolate
import FlowTypedArrayMember

/-! Build the ordinary object by successive writes (including repeated
labels), then visit the object's own keys. The value read for a key
becomes the receiver in Function.prototype.call. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeInvalidComposition
open TypedChangeInvalid
open TypedArrayFamily (Family Factory Features)
open Objects (Object Key Calls Heap)
open Objects.TypedArrays (Element)
open GeneratorMeta (V)
open Flow.Linear (Code machine require require_iff isolate isolate_iff)
open DataViewFlow (Trace)
open TypedArrayBrandComposition (send send_iff)
open TypedSetStoreComposition (assertResult assert_iff)
variable {e : Element} {f : Factory} {p : TypedChangeInvalid.Program} {m : Method}
  {o u : Object} {k : Key} {rows : Table} {v : V} {d : Bool}

def write (pair : Values.Text × Receiver) : Code Object Unit :=
  .read fun a => .write (a.put (label pair.1) (.fresh pair.2.value)) (.done ())

theorem write_iff {x : Values.Text × Receiver} :
    Flow.Runs machine (write x) o () u ↔ u = o.put (label x.1) (.fresh x.2.value) :=
  ⟨fun ok => by cases ok with | read pr => cases pr with | write next => cases next; rfl,
   by rintro rfl; exact .read (.write .done)⟩

theorem record_iff :
    Trace (Flow.Series.compile write rows) o () u ↔ u = record o rows := by
  rw [Trace,Flow.VM.execution_iff]
  induction rows generalizing o with
  | nil => exact ⟨fun h => by cases h; rfl,by intro h; cases h; exact .done⟩
  | cons x xs ih =>
    rcases x with ⟨s,v⟩
    rw [Flow.Series.cons,record]
    constructor
    · rintro ⟨_,first,last⟩
      obtain rfl := write_iff.mp first
      exact ih.mp last
    · exact fun h => ⟨_,write_iff.mpr rfl,ih.mpr h⟩

def Field (o : Object) (k : Key) :=
  ∃ s v, k = label s ∧ o.own k = some (.fresh v) ∧ Objects.TypedArrays.read realm.slots v = none

def project (o : Object) : Heap Unit := ⟨[o],()⟩

def lookup (cb : Calls Unit) (o : Object) (k : Key) : Code TypedArrayBrands.Store
    (Objects.Completion V × Heap Unit) :=
  isolate (project o) (TypedIntrinsic.read cb 0 k 1)

theorem data {cb : Calls Unit} (has : o.own k = some (.fresh v)) :
    Flow.Runs machine (lookup cb o k) realm (.normal v,project o) realm :=
  isolate_iff.mpr ⟨TypedIntrinsic.read_iff.mpr ⟨_,.own rfl has,.data⟩,rfl⟩

def borrowed (m : Method) (v : V) :=
  assertResult (send .call (.object m.entry.id) (.object TypedArrayBrands.prototypeId)
    (v::m.args)) (.fail .slot)

variable {t : TypedArrayBrands.Store}

theorem borrowed_iff : Trace (borrowed m v) realm () t ↔
    borrow m v = some (.fail .slot) ∧ t = realm := assert_iff.trans send_iff

def check (m : Method) (cb : Calls Unit) (o : Object) (k : Key) :=
  (lookup cb o k).bind fun x => match x.1 with
  | .normal v => borrowed m v
  | _ => .blocked "receiver table lookup failed"

theorem check_iff {cb : Calls Unit} (has : o.own k = some (.fresh v)) :
    Trace (check m cb o k) realm () t ↔ borrow m v = some (.fail .slot) ∧ t = realm := by
  rw [← borrowed_iff,Trace,Trace,Flow.Linear.trace_iff,Flow.Linear.trace_iff,check,
    Flow.Linear.sequence,Flow.Linear.runs_iff.mp (data (cb:=cb) has)]
  rfl

end JsProof.Test262.TypedChangeInvalidComposition
