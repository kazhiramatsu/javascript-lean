import ObjectKeyedConstructorRules

/-!
A pending throw wins over failure in return. The return callback's heap
survives. IteratorStepValue failure has a different exit even when the
same error object would be thrown by the adder.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

namespace Constructor
open Assignment.Closing (Hooks Closed invoke returnKey)
variable {S : Type} {ops : Hooks S} {ctx : Context} {h t : Heap S} {r : Record}
  {it i : ObjectId} {e k : Value} {why : Reason} {atStage : Origin} {args : List Value}

theorem noSource (ctx : Context) (ops : Hooks S) (h : Heap S) :
    Runs ctx ops h (.start none) ⟨.complete,.normal (.object ctx.self),h⟩ :=
  .more (q := complete ctx) ⟨rfl,rfl⟩ .done

theorem adderPrimitive (ctx : Context) (ops : Hooks S) (h : Heap S) (i : ObjectId) (d : Datum) :
    Runs ctx ops h (.check i (.primitive d)) ⟨.notCallable,.typeError,h⟩ :=
  .more (q := .stop .notCallable .typeError) ⟨rfl,rfl⟩ .done

theorem nextFailure (ctx : Context) (did : call ops h r.iter [] r.next = (why.completion,t)) :
    Runs ctx ops h (.advance r) ⟨.advance,why.completion,t⟩ := by
  refine .more (q := .stop .advance why.completion) ⟨_,did,?_⟩ .done
  cases why <;> rfl

theorem doneFailure (ctx : Context)
    (did : Get ops.call h i doneKey (.object i) h.nodes.length (why.completion,t)) :
    Runs ctx ops h (.done r i) ⟨.done,why.completion,t⟩ := by
  refine .more (q := .stop .done why.completion) ⟨_,did,?_⟩ .done
  cases why <;> rfl

theorem valueFailure (ctx : Context)
    (did : Get ops.call h i valueKey (.object i) h.nodes.length (why.completion,t)) :
    Runs ctx ops h (.value r i) ⟨.value,why.completion,t⟩ := by
  refine .more (q := .stop .value why.completion) ⟨_,did,?_⟩ .done
  cases why <;> rfl

theorem invalidEntry (ops : Hooks S) (h : Heap S) (r : Record) (d : Datum)
    (paired : ctx.kind.paired = true) :
    Step ctx ops h (.entry r (.primitive d)) h (.close r.iter .notPair .typeError) := by
  rw [Step,action,ite_eq_left paired]
  exact ⟨rfl,rfl⟩

theorem firstFailure (ctx : Context)
    (did : Get ops.call h i (Assign.indexKey 0) (.object i) h.nodes.length (why.completion,t)) :
    Step ctx ops h (.first r i) t (.close r.iter .first why) := by
  refine ⟨_,did,?_⟩
  cases why <;> rfl

theorem secondFailure (ctx : Context)
    (did : Get ops.call h i (Assign.indexKey 1) (.object i) h.nodes.length (why.completion,t)) :
    Step ctx ops h (.second r i k) t (.close r.iter .second why) := by
  refine ⟨_,did,?_⟩
  cases why <;> rfl

theorem addFailure
    (did : call ops h ctx.self args (.object r.adder) = (why.completion,t)) :
    Step ctx ops h (.add r args) t (.close r.iter .add why) := by
  refine ⟨_,did,?_⟩
  cases why <;> rfl

theorem closePreserves {got : Outcome S Value}
    (did : Get ops.call h it returnKey (.object it) h.nodes.length got) :
    Runs ctx ops h (.close it atStage why) ⟨atStage,why.completion,(invoke ops it got).2⟩ := by
  refine .more (q := .stop atStage why.completion) ⟨_,⟨_,did,?_⟩,rfl⟩ .done
  cases why <;> rfl

theorem closeCall {fn : ObjectId}
    (did : Get ops.call h it returnKey (.object it) h.nodes.length (.normal (.object fn),t))
    (yes : ops.callable t fn = true) :
    Runs ctx ops h (.close it atStage why)
      ⟨atStage,why.completion,(ops.call fn (.object it) [] t).2⟩ := by
  have done := closePreserves (ctx := ctx) (atStage := atStage) (why := why) did
  rw [invoke,ite_eq_left yes] at done
  exact done

theorem closePriority {out : End S} {got : Outcome S Value}
    (did : Get ops.call h it returnKey (.object it) h.nodes.length got)
    (runs : Runs ctx ops h (.close it atStage why) out) :
    out = ⟨atStage,why.completion,(invoke ops it got).2⟩ :=
  runs.unique (closePreserves did)

end Constructor

end JsProof.Objects.Keyed
