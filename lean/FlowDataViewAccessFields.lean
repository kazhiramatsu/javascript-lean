import FlowDataViewAccessGetter

/-!
The returned descriptor is a separate data object. Reading its get
and set fields never invokes the accessor being described. In contrast,
a prototype read enters the actual getter with the prototype receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewAccessComposition
open Values Objects Objects.DataViews DataViewAccess
open TypedArrayBrands (V)
open PropertyComposition (Invocation)
open Flow (Runs)
variable {g : Getter} {bare : Bool} {expected : DataViews.Error}
  {h t : Heap Unit} {observer : Calls Unit} {sys : Flow.System (Heap Unit) Invocation Unit}
  {claims : Claims} {text : Values.Text} {target : DataViewBrand.Target}
  {p : DataViewAccess.Program} {strict helper : Bool}


open PropertyComposition (observe observe_iff seq seq_iff)

abbrev Trace {A : Type} (observer : Calls Unit) (code : Code A) (h : Heap Unit) (a : A)
    (t : Heap Unit) :=
  Flow.VM.Trace (PropertyComposition.expand observer [])
    (Flow.VM.start code h) (Flow.VM.start (.done a) t)

def descriptorHeap (g : Getter) : Heap Unit := ⟨[returned g],()⟩

def fields (g : Getter) (observer : Calls Unit) : Code Unit :=
  seq (observe observer 0 getterKey (.object (address g)) true)
    (observe observer 0 setterKey .undef true)

theorem fields_iff :
    Trace observer (fields g observer) (descriptorHeap g) () t ↔
      Get observer (descriptorHeap g) 0 getterKey (.object 0) 1
        (.normal (.object (address g)),descriptorHeap g) ∧
      Get observer (descriptorHeap g) 0 setterKey (.object 0) 1 (.normal .undef,t) := by
  rw [Trace,Flow.VM.execution_iff,fields,seq_iff]
  constructor
  · rintro ⟨u,a,b⟩
    obtain ⟨v,first,ok⟩ := observe_iff.mp a
    cases first.deterministic (extracted g observer).1
    obtain ⟨w,second,valid⟩ := observe_iff.mp b
    cases (Properties.same_iff w .undef).mp valid
    exact ⟨first,second⟩
  · rintro ⟨first,second⟩
    exact ⟨_,observe_iff.mpr ⟨_,first,(Properties.same_iff _ _).mpr rfl⟩,
      observe_iff.mpr ⟨_,second,(Properties.same_iff _ _).mpr rfl⟩⟩

def Extracts (g : Getter) : Prop :=
  prototype.own (key g) = some (descriptor g) ∧
    ∀ observer, Trace observer (fields g observer) (descriptorHeap g) () (descriptorHeap g)

theorem extracts_iff : Extracts g ↔ Extracted g :=
  ⟨fun ok => ⟨ok.1,fun f => fields_iff.mp (ok.2 f)⟩,
    fun ok => ⟨ok.1,fun f => fields_iff.mpr (ok.2 f)⟩⟩

def invokeDirect (g : Getter) : Code Reply :=
  Flow.OrdinaryAccess.get (dispatch g) DataViewDirect.prototype (key g)
    (.object DataViewDirect.prototype) 1

theorem direct_iff {r : Reply} :
    Trace (call g) (invokeDirect g) h r t ↔
      Get (call g) h DataViewDirect.prototype (key g) (.object DataViewDirect.prototype) 1 (r,t) := by
  rw [Trace,Flow.VM.execution_iff,invokeDirect,Objects.get_iff]
  exact Flow.OrdinaryAccess.get_iff (dispatches g) ..

theorem bare_iff :
    Trace (call g) (dispatch g (address g) .undef []) h .typeError h ↔
      call g (address g) .undef [] h = (.typeError,h) := by
  rw [Trace,Flow.VM.execution_iff,← Option.some.injEq]
  exact dispatches g (address g) .undef []

def Rejection (g : Getter) (bare : Bool) (expected : DataViews.Error) : Prop :=
  (if bare then Extracts g ∧ ∀ h, Trace (call g) (dispatch g (address g) .undef []) h .typeError h
   else Trace (call g) (invokeDirect g) heap .typeError heap) ∧
  Trace (call g) (getter (DataViewTable.slots DataViewDirect.initialStore)
    (fun _ => DataViewDirect.initialStore.load) (receiver bare) g) heap (.error .brand) heap ∧
  Failure.brand.error = expected

theorem rejection_iff : Rejection g bare expected ↔ Rejected g bare expected := by
  rw [Rejection,Rejected]
  apply and_congr
  · cases bare with
    | false => exact direct_iff
    | true =>
      exact and_congr extracts_iff ⟨fun all h => bare_iff.mp (all h),
        fun all h => bare_iff.mpr (all h)⟩
  · apply and_congr_left;intro _
    rw [Trace,Flow.VM.execution_iff,getter_iff,and_iff_left rfl]
    rfl

end JsProof.Test262.DataViewAccessComposition
