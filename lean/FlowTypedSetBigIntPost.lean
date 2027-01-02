import FlowTypedSetPrimitiveRun
import Test262TypedSetBigInt

/-! A syntax failure must be the freshly allocated exception. The
ordinary type error must leave the exception slot empty. Both outcomes
preserve all edits made by earlier commands. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetBigIntComposition
open TypedSetBigInt
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Transfer (End)
open TypedArrayFamily (Family Factory Features Visits)
open TypedSetPrimitive (State)
open TypedSetStore (Edits image Concrete Representative)
open TypedSetStoreComposition (buildBoth both_iff assertResult assert_iff)
open TypedSetGateComposition (Linked)
open TypedArrayFactoryComposition (followed required)
open TypedCtorNewComposition (expect expect_iff)
open TypedSequencePlans (Eventually)
open Flow.Linear (Code effect fetch require isolate)
open GeneratorMeta (V)
open Values (Number)
open DataViewFlow (Trace)
variable {e : Element} {f : Factory} {n fuel : Nat} {old next last : Edits}
  {x y : Number} {cmd : Command} {ans : Answer} {z u : End State}
  {cs ds : List Command} {p : TypedSetBigInt.Program}

def check (n : Nat) (old : Edits) (z : End State) : Answer → Code Unit Unit
  | .values xs =>
    require (z.phase = .result) <| require (z.status = .normal) <|
    require (z.heap.extra.data.syntaxError = none) <|
    expect (image (initialCells n) z.heap.extra.edits = xs)
  | .typeError =>
    require (z.phase = .put 0) <| require (z.status = .typeError) <|
    require (z.heap.extra.data.syntaxError = none) <| expect (z.heap.extra.edits = old)
  | .syntaxError =>
    require (z.phase = .put 0) <| require (z.status = .thrown (.object 8)) <|
    require (z.heap.extra.data.syntaxError = some 8) <|
    require (z.heap.node 8 = some syntaxObject) <| expect (z.heap.extra.edits = old)

theorem check_iff : Trace (check n old z ans) () () () ↔ ans.Holds n old z := by
  cases ans with
  | values =>
    rw [check,required,required,required,expect_iff]
    constructor
    · rintro ⟨a,b,c,d⟩; exact .values a b c d
    · intro ok; cases ok with | values a b c d => exact ⟨a,b,c,d⟩
  | typeError =>
    rw [check,required,required,required,expect_iff]
    constructor
    · rintro ⟨a,b,c,d⟩; exact .typeError a b c d
    · intro ok; cases ok with | typeError a b c d => exact ⟨a,b,c,d⟩
  | syntaxError =>
    rw [check,required,required,required,required,expect_iff]
    constructor
    · rintro ⟨a,b,c,d,g⟩; exact .syntaxError a b c d g
    · intro ok; cases ok with | syntaxError a b c d g => exact ⟨a,b,c,d,g⟩

def Methods (e : Element) (n : Nat) (f : Factory) :=
  ∀ cap, Linked (TypedStaticStore.layout (initialCells n).length e f) cap

def post (e : Element) (n : Nat) (f : Factory) (old : Edits) (ans : Answer)
    (z : End State) : Code Unit Edits :=
  (check n old z ans).bind fun _ =>
    (buildBoth (initialCells n) z.heap.extra.edits e f).bind fun _ => .done z.heap.extra.edits

theorem post_iff (method : Methods e n f) :
    Trace (post e n f old ans z) () next () ↔
      ans.Holds n old z ∧ Concrete (initialCells n) next e f ∧ z.heap.extra.edits = next := by
  have done : Trace (.done z.heap.extra.edits) () next () ↔ z.heap.extra.edits = next := by
    rw [Trace,Flow.VM.execution_iff,Flow.Runs.done_iff,and_iff_left rfl]
  rw [post,followed,check_iff,followed,done]
  constructor
  · rintro ⟨ok,run,eq⟩
    cases eq
    exact ⟨ok,both_iff.mp ⟨run,method⟩,rfl⟩
  · rintro ⟨ok,stores,rfl⟩
    exact ⟨ok,(both_iff.mpr stores).1,rfl⟩

end JsProof.Test262.TypedSetBigIntComposition
