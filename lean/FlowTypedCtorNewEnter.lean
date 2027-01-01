import FlowTypedCtorNewObserve
import Test262TypedCtorNewCall

/-! Constructor arguments are evaluated before entering a direct call.
A missing NewTarget leaves every continuation untouched, even one that
would mutate the heap or fail while reading a prototype. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorNewComposition
open TypedCtorNew
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open Values (Datum)
open Flow.Linear (Code machine expansion fetch require isolate isolate_iff)
open DataViewFlow (Trace)
open Flow (Runs)
open TypedArrayFactoryComposition (followed required)
variable {x : Source} {e src : Element} {le : Bool} {f : Factory}
  {cs : Column} {mem : Bytes} {post : TypedCtorNew.Post} {a : Actual} {b : Buffer} {n : Nat}
open Objects.TypedArrays.Entry (First Path Enter gate gate_iff)
open Objects.DataViews (Error)
open TypedArraySetup (plan maximum)
open TypedArrayFactoryComposition (execute execute_iff)
open Objects (ObjectId)
variable {S A : Type} {state : S} {target : Option ObjectId} {arg : First} {fault : Error}

def enter (target : Option ObjectId) (arg : First) (next : Path → Code S (Except Error A)) :
    Code S (Except Error A) :=
  match gate target arg with
  | .error e => .done (.error e)
  | .ok p => next p

theorem early (failure : Enter target arg (.error fault)) (next : Path → Code S (Except Error A)) :
    Trace (enter target arg next) state (.error fault) state := by
  rw [enter,gate_iff.mpr failure]
  exact .refl

theorem entered {path : Path} (hit : Enter target arg (.ok path))
    (next : Path → Code S (Except Error A)) : enter target arg next = next path := by
  rw [enter,gate_iff.mpr hit]

def factory (n : Nat) (e : Element) (f : Factory) : Code Unit Unit :=
  require (f ≠ .immutable) <|
    (executeAt (execute (plan (n*e.bytes) f)) ⟨0,0⟩ () ⟨n*e.bytes,maximum (n*e.bytes) f⟩).bind
      fun _ => index n

theorem factory_iff : Trace (factory n e f) () () () ↔ FactoryReady n e f := by
  rw [factory,required,followed,executeAt_iff,execute_iff,index_iff]
  exact Iff.rfl

def prepare (e : Element) (f : Factory) (le : Bool) : Actual → Code Unit Unit
  | .omitted | .record | .infinity => .done ()
  | .buffer b => index (b.size.eval e)
  | .count n => factory n e f
  | .madeEmpty =>
    require (Objects.Arrays.literal (some 0) [] = some (Objects.Arrays.build (some 0) 0 [])) <|
    factory 0 e f
  | .typed n => (build (.count n) e f le).bind fun _ => .done ()

theorem prepare_iff : Trace (prepare e f le a) () () () ↔ a.Prepared e f le := by
  cases a with
  | omitted | record | infinity => exact ⟨fun _ => trivial,fun _ => .refl⟩
  | buffer => exact index_iff
  | count => exact factory_iff
  | madeEmpty =>
    rw [prepare,required,factory_iff]
    exact Iff.rfl
  | typed n =>
    rw [prepare,Trace,Flow.VM.execution_iff,Runs.bind_iff]
    constructor
    · rintro ⟨_,⟨⟩,act,_⟩
      exact ⟨_,built (Flow.VM.execution_iff.mpr act)⟩
    · rintro ⟨_,ok⟩
      obtain ⟨image,ran,_⟩ := realize ok
      exact ⟨image,(),Flow.VM.execution_iff.mp ran,.done⟩

def call (e : Element) (f : Factory) (le : Bool) (a : Actual) :
    Code Unit (Except Error Unit) :=
  (prepare e f le a).bind fun _ =>
    require ((TypedArrayBrands.Node.concrete e).callable = true) <|
      enter none (a.first f) (fun _ => .blocked "unexpected construction")

theorem call_iff :
    Trace (call e f le a) () (.error .typeError) () ↔ Rejected e f le a := by
  rw [call,followed,prepare_iff,required]
  exact ⟨fun ok => rejected ok.1,fun ok => ⟨ok.prepared,ok.entered,early ok.failure _⟩⟩

def reject (e : Element) (f : Factory) (le : Bool) (a : Actual) : Code Unit Unit :=
  (call e f le a).bind fun out =>
    match out with
    | .error .typeError => .done ()
    | _ => .blocked "expected a TypeError"

theorem reject_iff :
    Trace (reject e f le a) () () () ↔ Rejected e f le a := by
  rw [reject,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨out,⟨⟩,act,done⟩
    cases out with
    | ok => cases done
    | error err =>
      cases err <;> first | exact call_iff.mp (Flow.VM.execution_iff.mpr act) | cases done
  · exact fun ok => ⟨.error .typeError,(),Flow.VM.execution_iff.mp (call_iff.mpr ok),.done⟩

end JsProof.Test262.TypedCtorNewComposition
