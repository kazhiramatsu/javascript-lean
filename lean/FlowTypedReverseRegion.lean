import Test262TypedReverse
import FlowTypedSwapComplete
import FlowTypedRegionConversions
import FlowTypedStorageGetter
import FlowTypedViewValidation

/-! Prepare both views on a single backing store. The lookup receiver
is the individual view id even when the prototype is shared. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedReverseComposition
open TypedReverse
open TypedArrayFamily (Family Factory Features)
open Objects.TypedArrays (Element Witness)
open Values (Datum)
open TypedArrayStates (bufferId targetId secondId)
open TypedArrayBrands (number)
open ByteConversions (Column atIndex)
open TypedSwapComposition (Reversed reversed_iff)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {e : Element} {w : Witness} {le : Bool} {i id n m : Nat}
  {s t : Objects.DataViews.History} {len : Option Nat} {xs : Column}
  {q : TypedReverse.Plan} {p : Turn} {long : Bool} {es : List Element}
open TypedArrayFamily (projection address)
open TypedStorage (Returned returned_iff)

def Entry (w : Witness) :=
  let e := w.view.element
  let h := projection e .prototype (.named "reverse")
  let k := TypedArrayProperties.propertyKey (.named "reverse")
  TypedArrayBrands.resolve .prototype "reverse" = some method ∧
  (∀ fn : Objects.Calls Unit, Trace (Flow.OrdinaryAccess.get (TypedIntrinsic.dispatch fn)
    (address .prototype e) k (.object w.id) 2) h (.normal (.object method.id)) h) ∧
  ∀ slots load, slots w.id = some w.view → load w.view.buffer = w.capacity →
    Trace (Flow.TypedValidation.enter slots load (.object w.id)) () (.normal w) ()

theorem entry_iff : Entry w ↔ Opened w := by
  constructor
  · rintro ⟨m,get,validate⟩
    refine ⟨m,?_,fun a b c d => Flow.TypedValidation.enter_iff.mp (validate a b c d)⟩
    dsimp only
    intro fn
    have result := Flow.VM.execution_iff.mp (get fn)
    rw [Flow.OrdinaryAccess.get_iff (TypedIntrinsic.dispatches fn)] at result
    exact Objects.get_iff.mpr result
  · intro ok
    refine ⟨ok.resolved,?_,fun a b c d => Flow.TypedValidation.enter_iff.mpr (ok.validated a b c d)⟩
    intro fn
    apply Flow.VM.execution_iff.mpr
    rw [Flow.OrdinaryAccess.get_iff (TypedIntrinsic.dispatches fn)]
    exact Objects.get_iff.mp (ok.inherited fn)

def conversions (len : Option Nat) : TypedRegionComposition.Steps Unit :=
  ⟨.done (.ok 0), len.map (fun size => .done (.ok size))⟩

theorem implemented : TypedRegionComposition.Implements (conversions len) (input e len) := by
  refine ⟨fun _ => rfl,?_⟩
  cases len with
  | none => exact trivial
  | some _ => exact fun _ => rfl

def Ready (e : Element) (id n : Nat) (len : Option Nat) :=
  let x := witness e id n
  Trace (TypedRegionComposition.construct (input e len) id (conversions len)) () (.ok x) () ∧
  Entry x ∧ x.length = some n ∧ {x with id:=targetId} = (layout e n).record (.live capacity) ∧
  TypedStorage.Returned (layout e n) (.live capacity) .length (number n) ∧
  TypedStorage.Returned (layout e n) (.live capacity) .buffer (.object bufferId) ∧
  TypedSwaps.Named n

theorem ready_iff : Ready e id n len ↔ Prepared e id n len := by
  unfold Ready
  dsimp only
  rw [TypedRegionComposition.construct_iff implemented,entry_iff,returned_iff,returned_iff]
  exact ⟨fun ⟨a,b,c,d,v,f,g⟩ => ⟨a,b,c,d,⟨v,f⟩,g⟩,fun ok =>
    ⟨ok.created,ok.entry,ok.size,ok.focus,ok.getters.1,ok.getters.2,ok.names⟩⟩

def Aliased (e : Element) (n m : Nat) :=
  let x := witness e targetId n
  let y := witness e secondId m
  SameBacking x y ∧
  Trace (Flow.TypedValidation.enter (slots x y) load (.object x.id)) () (.normal x) () ∧
  Trace (Flow.TypedValidation.enter (slots x y) load (.object y.id)) () (.normal y) ()

theorem aliased_iff : Aliased e n m ↔ Together e n m := by
  unfold Aliased
  dsimp only
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,Flow.TypedValidation.enter_iff.mp b,Flow.TypedValidation.enter_iff.mp c⟩,
    fun ok => ⟨ok.aliasing,Flow.TypedValidation.enter_iff.mpr ok.checks.1,
      Flow.TypedValidation.enter_iff.mpr ok.checks.2⟩⟩

end JsProof.Test262.TypedReverseComposition
