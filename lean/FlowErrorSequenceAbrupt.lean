import FlowErrorSequenceOrder

/-!
These observations quantify over every possible continuation of
AggregateError iteration. Each attempted conversion starts from the heap
produced by the previous constructor and preserves the event order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorSequenceComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ErrorTextComposition (Operation)
open ErrorCauseComposition (Ports Models next_eq)
open Objects (Heap ObjectId Key)
open Flow.ObjectEffect (next)
open Values (Text)
open ErrorCause (V causeKey)
open ErrorSequence (Labels Event Store realm ops access onRead before initialAgg)
open GlobalVisibility (varKey)
open ErrorRender (text)
open Objects.ErrorText (messageKey)
variable {h t : Store} {i j : ObjectId} {v : V} {k : Key} {s : Labels}
  {msg options : V} {c : Objects.Completion V}
  {post : Tail Log} {finish : ErrorSequence.Finish Log}

open ErrorSequence (blank returnedSymbol rejectedSymbol dropped firstDrop secondDrop thirdDrop)

def SymbolFailure (iterator : Tail Log) :=
  Trace (agg blank (.symbol 2) iterator) (realm blank) .typeError returnedSymbol ∧
  returnedSymbol.extra = [] ∧
  Trace (agg blank (.object 32) iterator) returnedSymbol .typeError rejectedSymbol ∧
  rejectedSymbol.extra = [.symbol] ∧
  rejectedSymbol.node (before returnedSymbol).nodes.length = some (ErrorRender.make 20 none)

theorem symbol_iff (agree : Implements post finish) :
    SymbolFailure post ↔ ErrorSequence.SymbolFailure finish :=
  and_congr (agg_iff agree) (and_congr Iff.rfl (and_congr (agg_iff agree) Iff.rfl))

theorem all_symbols :
    (∀ it, SymbolFailure it) ↔ ∀ it, ErrorSequence.SymbolFailure it := by
  constructor
  · intro traces f
    let body : Tail Log := fun id => Flow.ObjectEffect.lift (f id)
    have agrees : Implements body f := fun _ _ => action ..
    exact (symbol_iff agrees).mp (traces body)
  · intro runs iterator
    have agrees : Implements iterator (fun id => effect (iterator id)) := fun _ _ => rfl
    exact (symbol_iff agrees).mpr (runs _)

def ThrowsAt (s : Labels) (h : Store) (i : ObjectId) (e : Event) :=
  let a := initialAgg h
  let b := dropped h e
  Trace (ErrorTextComposition.convert (ops s) (.object i)) a
    (.throwValue (.object a.nodes.length)) b ∧
  (∀ it, Trace (agg s (.object i) it) h (.throwValue (.object a.nodes.length)) b) ∧
  ExceptionSeen b a.nodes.length [] ∧
  b.node (before h).nodes.length = some (ErrorRender.make 20 none)

theorem throws_iff {e : Event} : ThrowsAt s h i e ↔ ErrorSequence.ThrowsAt s h i e := by
  refine and_congr ?_ (and_congr all_iff (and_congr exception_iff Iff.rfl))
  rw [Trace,trace_iff,ErrorTextComposition.convert_eq]

def HookFailures (s : Labels) :=
  ThrowsAt s (realm s) 36 .exotic ∧
  ThrowsAt s (firstDrop s) 37 .showText ∧
  ThrowsAt s (secondDrop s) 38 .valueOf ∧
  (firstDrop s).extra = [.exotic] ∧
  (secondDrop s).extra = [.exotic,.showText] ∧
  (thirdDrop s).extra = [.exotic,.showText,.valueOf]

theorem hooks_iff : HookFailures s ↔ ErrorSequence.HookFailures s :=
  and_congr throws_iff (and_congr throws_iff (and_congr throws_iff Iff.rfl))

end JsProof.Test262.ErrorSequenceComposition
