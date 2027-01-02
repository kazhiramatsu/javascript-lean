import FlowTypedInputBigPort
import FlowTypedColumnPrepare
import FlowTypedCtorNewData

/-! Check the individual failure classes or, on success, compare
both the written prefix and every byte-order-specific factory image. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputBigComposition
open TypedInputBig
open TypedInputCells (Memory)
open TypedInputHooks (route)
open TypedInput (request)
open TypedSetBigInt (Command Answer)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.ObjectInput (shared)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features Visits bigints)
open Flow.Linear (Code effect sequence fetch require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {p : TypedInputBig.Program} {e : Element} {h t : Memory}
  {out : End TypedInputCells.State} {s : Carrier} {f : Factory} {ans : Answer} {xs : List V}
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (required)
open TypedArrayFamily (Factory)
open TypedInputCellsComposition (Image image_iff)
open TypedColumnPlans (prepare prepared_iff)

def Answered (xs : List V) (s : Carrier) (out : End TypedInputCells.State)
    (e : Element) (f : Factory) : Answer → Prop
  | .typeError =>
    Trace (require (out.phase = .put) <| require (out.status = .typeError) <|
      require (out.heap.extra.raw = []) <| expect (out.heap.extra.error = none)) () () ()
  | .syntaxError =>
    ∃ id, Trace (require (out.phase = .put) <| require (out.heap.extra.raw = []) <|
      require (out.heap.extra.error = some id) <|
      require (out.status = .throwValue (.object id)) <|
      expect (out.heap.node id = some syntaxObject)) () () ()
  | .values ys =>
    Trace (require (out.phase = .result) <|
      require (out.status = .normal (.object (location xs s).target)) <|
      require (out.heap.extra.raw.length = xs.length) <|
      expect (out.heap.extra.error = none)) () () () ∧
    Image (location xs s) e out.heap.extra.raw ys ∧
    ∀ le, ∃ log, Trace (prepare out.heap.extra.raw e f le) () (ys,log) ()

theorem answered_iff : Answered xs s out e f ans ↔ TypedInputBig.Answered xs s out e f ans := by
  cases ans with
  | typeError =>
    rw [Answered,required,required,required,expect_iff]
    constructor
    · exact fun ⟨op,threw,raw,err⟩ => .typeError op threw raw err
    · intro ok
      cases ok with
      | typeError op threw raw err => exact ⟨op,threw,raw,err⟩
  | syntaxError =>
    rw [Answered]
    constructor
    · rintro ⟨id,hit⟩
      rw [required,required,required,required,expect_iff] at hit
      exact .syntaxError hit.1 hit.2.1 hit.2.2.1 hit.2.2.2.1 hit.2.2.2.2
    · intro ok
      cases ok with
      | @syntaxError id op raw slot threw err =>
        refine ⟨id,?_⟩
        rw [required,required,required,required,expect_iff]
        exact ⟨op,raw,slot,threw,err⟩
  | values =>
    rw [Answered,required,required,required,expect_iff,image_iff]
    constructor
    · rintro ⟨⟨op,answer,raw,err⟩,image,table⟩
      refine .values op answer raw err image (fun le => ?_)
      obtain ⟨log,trace⟩ := table le
      exact ⟨log,prepared_iff.mp trace⟩
    · intro ok
      cases ok with
      | values op answer raw err image table =>
        refine ⟨⟨op,answer,raw,err⟩,image,fun le => ?_⟩
        obtain ⟨log,ready⟩ := table le
        exact ⟨log,prepared_iff.mpr ready⟩

def literal (xs : List V) : Code Unit Objects.Object :=
  fetch (Objects.Arrays.literal (some TypedStaticGate.Id.arrayProto) (xs.map some)) .done

theorem literal_iff : Trace (literal xs) () (data xs) () ↔
    Objects.Arrays.literal (some TypedStaticGate.Id.arrayProto) (xs.map some) = some (data xs) := by
  rw [literal,Trace,Flow.VM.execution_iff,Flow.Linear.fetch_done]
  exact and_iff_left rfl

def Derived (xs : List V) (ans : Answer) (e : Element) (f : Factory)
    (out : End TypedInputCells.State) :=
  Trace (literal xs) () (data xs) () ∧ TypedArrayWrite.isBig e = true ∧
  Flow.TypedSequence.Constructed (port (route f).1) (TypedInputBig.machine (route f).1)
    e request (initial xs (route f).1) out ∧
  Trace (expect (Prepared xs (route f).1 out)) () () () ∧ Answered xs (route f).1 out e f ans

theorem derived_iff : Derived xs ans e f out ↔ TypedInputBig.Derived xs ans e f out := by
  rw [Derived,literal_iff,Flow.TypedSequence.construct_iff (models _),expect_iff,answered_iff]
  exact ⟨fun ⟨lit,big,run,gen,claims⟩ => ⟨lit,big,run,fun _ other => other.unique run,gen,claims⟩,
    fun ok => ⟨ok.literal,ok.family,ok.action,ok.generated,ok.assertions⟩⟩

end JsProof.Test262.TypedInputBigComposition
