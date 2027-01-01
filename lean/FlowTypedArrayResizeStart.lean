import FlowTypedArrayResizeEvidence

/-!
Resolve both advertised functions. The helper reads element width,
allocates the requested range and validates the fixed view before the
three resize requests. Only this initial allocation presumes success.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayResizeComposition
open Objects TypedArrays Flow.Linear TypedArrayFamily TypedArrayStates TypedArrayResize
open TypedArraySetup (Extent)
open DataViews (Bytes)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (followed required)
variable {s : Setup} {k : Element} {item : Step} {resources le : Bool}
  {p : TypedArrayResize.Program} {fb : Calls Unit} {r : Schedule} {ev : Event}
  {h : History} {strict : Bool}
variable {a t : State}


open TypedArrayBrands (typeName Store)
open TypedArrayFactoryComposition (prototype prototype_iff)

def headers (p : TypedArrayResize.Program) (h : Store) : Code Unit Unit :=
  fetch (shared .prototype (.named p.property.name)) fun
    | .data v _ _ _ =>
      Flow.Linear.require (Assignments.ascii (typeName h v) = p.typeofMethod) <|
        fetch (Constructors.lookup (Properties.standard "ArrayBuffer")
          ["ArrayBuffer","prototype","resize"]) fun entry =>
        Flow.Linear.require (Constructors.isConstructor (.method entry) = false) <|
          Flow.Linear.require (functionTag = p.typeofResize) (.done ())
    | _ => .blocked "missing typed method"

theorem headers_iff {h : Store} : Trace (headers p h) () () () ↔ Headers p := by
  rw [headers,(p.property.callable h).2,fetch]
  dsimp only
  rw [required,(p.property.callable h).1,Constructors.lookup_iff.mpr resize_intrinsic.1,
    fetch,required,required,← preflight_iff,preflight,decide_eq_true_eq]
  exact ⟨fun ⟨method,_,tag,_⟩ => ⟨method,tag⟩,
    fun ⟨method,tag⟩ => ⟨method,resize_intrinsic.2,tag,Flow.VM.execution_iff.mpr .done⟩⟩

def allocate (size : Extent) : Code Unit Extent :=
  (isolate ⟨0,0⟩ (TypedArrayFactoryComposition.step (.allocate size.bytes size.limit))).bind
    fun result => .done result.2

theorem allocate_eq {b : Extent} (ok : b.bytes ≤ b.limit) :
    effect (allocate b) () = some (b,()) := by
  rw [allocate,Flow.Linear.sequence,isolate_eq,TypedArrayFactoryComposition.step,
    Flow.Linear.require,ite_eq_left ok]
  rfl

def initView (s : Setup) (k : Element) : Code Unit State :=
  fetch (own k .constructor (.named "BYTES_PER_ELEMENT")) fun width =>
  Flow.Linear.require (width = .data (TypedArrayBrands.number k.bytes) false false false) <|
  (allocate (s.extent k)).bind fun size =>
  (prototype k).bind fun _ =>
  Flow.Linear.require ((s.layout k).offset % k.bytes = 0) <|
    let h := (s.layout k).store (.live size.bytes)
    match validate h.slots h.load target with
    | .normal _ => .done ⟨size,DataViews.zeros⟩
    | _ => .blocked "invalid initial typed array"

theorem initial_eq (valid : s.valid = true) (k : Element) :
    effect (initView s k) () = some (start s k DataViews.zeros,()) := by
  obtain ⟨align,limit,_,live⟩ := valid_setup valid k
  have proto := trace_iff.mp (prototype_iff.mpr (TypedArrayInstances.prototype_read k))
  rw [initView,(widths k).1,fetch,Flow.Linear.require,ite_eq_left rfl,
    Flow.Linear.sequence,allocate_eq limit]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [Flow.Linear.sequence,proto]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.require,ite_eq_left align,live]
  rfl

end JsProof.Test262.TypedArrayResizeComposition
