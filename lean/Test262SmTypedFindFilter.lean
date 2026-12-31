import Test262SmTypedFindSearch
import ObjectArrayDenseFilter
import Test262Reflexivity

/-!
Project the frozen constructor references for read-only callbacks. Connect the shared constructor lookup to the six selected floats, run the ordinary Array filter including its indexed writes, and retain the ordered forEach visitor sequence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedFilter
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedArrayBrands (Entry resolve)
open SmTypedWalk (Input Checked Backed Created checkInput created input_iff)

open SmTypedMethods (Method Header Trap Ready snapshot ready trapped poison installed)
open SmTypedPoisonBuffer (trap)

open SmTypedClone (ValuesFit)
open SmTypedAcross (Returned donorTag finishAs)
open SmTypedShell (order)

open ArrayCallback (Invocation Progress Trail)
open TypedArrays.Callback (Plan Traversal)
open TypedArrayStates (callbackId)
open SmTypedData (Admitted Constructed physical construct floats selected)

open ArrayCallback.Dense (buffer ops events request)
open ArrayCallback.DenseFilter (Filtered keep)

def store (xs : List V) : Store := ⟨[{},buffer (some 0) xs,fn 0 "" 1],()⟩
def subjects := (roster .any).map Ctor.value

def classify (v : V) := flag (selected.any (fun c => decide (c.value = v)))

def shown (c : Ctor) : Bool :=
  decide (keep classify c.value = SmTypedData.floating c.element)

theorem selectedExactly : (roster .any).all shown = true := by kernel_rfl

theorem classifies (mem : c ∈ roster .any) :
    keep classify c.value = match c.lookup with
      | some base => SmTypedData.floating base.element
      | none => SmTypedData.floating c.element := by
  have direct : keep classify c.value = SmTypedData.floating c.element :=
    of_decide_eq_true ((Values.checked_all ..).mp selectedExactly _ mem)
  exact direct.trans (SmTypedData.selected_base mem).symm

theorem correspondence {xs : List Ctor} (members : ∀ c ∈ xs, c ∈ roster .any) :
    (xs.map Ctor.value).filter (keep classify) =
      (xs.filter (fun c => SmTypedData.floating c.element)).map Ctor.value := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    have mem := members c (.head _)
    have done := ih fun k h => members k (.tail _ h)
    have direct : keep classify c.value = SmTypedData.floating c.element :=
      (classifies mem).trans (SmTypedData.selected_base mem)
    rw [List.map_cons,List.filter_cons,List.filter_cons,direct,done]
    split <;> rfl

theorem filtered :
    ∃ t, Filtered deny (store subjects) t 1 2 classify (some 0) subjects
      (selected.map Ctor.value) := by
  have rows := correspondence (xs:=roster .any) fun _ h => h
  change subjects.filter (keep classify) = selected.map Ctor.value at rows
  rw [← rows]
  exact ArrayCallback.DenseFilter.execute deny 2 _
    (show (store subjects).node 1 = some (buffer (some 0) subjects) by rfl) (by decide)

def ForEach (xs : List V) :=
  ArrayCallback.Executes (ops deny 2 (fun _ => true)) (store xs) (request 1 2)
    ⟨.normal .undef,store xs,events 1 2 0 xs⟩

theorem ordered (xs : List V) (limit : xs.length ≤ Arrays.maxLength) : ForEach xs :=
  ArrayCallback.Dense.executes deny 2
    (show (store xs).node 1 = some (buffer (some 0) xs) by rfl) limit
    ((Values.checked_all ..).mpr fun _ _ => rfl)

def Ordered (xs : List Ctor) (body : Ctor → Prop) :=
  ForEach (xs.map Ctor.value) ∧ ∀ c ∈ xs, body c

def Selection (body : Ctor → Prop) :=
  SmTypedShell.Read .any ∧
  (∃ t, Filtered deny (store subjects) t 1 2 classify (some 0) subjects
    (selected.map Ctor.value)) ∧ Ordered selected body

theorem select (ok : ∀ c ∈ selected, body c) : Selection body :=
  ⟨SmTypedShell.combined,filtered,ordered _ (by decide),ok⟩

end JsProof.Test262.SmTypedFilter
