import JSourceGetOnlyOwn

/-! Use a fetched heap object and its method slots to discharge the
    local hypotheses. The existence proof constructs both families of
    derivation. Inversion is specific to the repaired execution. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m addr x y t : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}
  {q : GetRequest} {r : Getter} {p : Expression} {out : E .t_out}
  {d : Option Descriptor}

theorem UniqueGet.report (layout : StringOwn.Layout st l o c m str)
    (valid : Text.Valid word) (witness : DataGet.Read cfg st cx l word d v) :
    UniqueGet.answerAt o str word = some d := by
  obtain ⟨k,prior,_,name,both,_,_,seen,_⟩ := witness
  obtain ⟨entry,computed,eq⟩ := UniqueGet.forced layout valid both.execution (by
    change op {} "spec_object_get_own_prop" [l.val,k.val] = _
    rw [name]
    exact node_eq r832 (both_ok layout.ready.pointer (text_clean _)))
  exact StringOwn.reply_inj (eq.symm.trans seen) ▸ computed

theorem UniqueGet.table (layout : StringOwn.Layout st l o c m str)
    (valid : Text.Valid word) (computed : UniqueGet.answerAt o str word = some d) :
    StringReplay.LookupAt st l word d := by
  unfold UniqueGet.answerAt at computed
  cases hit : o.own (.string word) with
  | none =>
    rw [hit] at computed
    exact StringBox.report layout valid hit computed
  | some desc =>
    rw [hit] at computed
    cases Option.some.inj computed
    exact layout.ready.string_read layout.method valid hit

theorem UniqueGet.guard (layout : StringOwn.Layout st l o c (StringReplay.methods str) str)
    (valid : Text.Valid word) (last : d = none → o.prototype = none)
    (computed : UniqueGet.answerAt o str word = some d) :
    UniqueGet.Known st l.val word d := by
  refine ⟨layout.ready.state,layout.ready.pointer,?_,?_,?_,?_⟩
  · rw [layout.ready.found]; rfl
  · rw [layout.ready.found]; rfl
  · intro miss
    rw [layout.ready.found]
    change (o.prototype.map loc).getD nullV = nullV
    rw [last miss]
    rfl
  · intro cfg cx q r run code
    obtain ⟨entry,got,answer⟩ := UniqueGet.forced layout valid run code
    cases Option.some.inj (got.symm.trans computed)
    exact answer

theorem UniqueGet.upgrade (layout : StringOwn.Layout st l o c (StringReplay.methods str) str)
    (valid : Text.Valid word) (last : d = none → o.prototype = none)
    (yields : UniqueGet.Yields d v) (witness : DataGet.Read cfg st cx l word d v) :
    UniqueGet.Exact cfg st cx l word d v :=
  UniqueGet.exact (UniqueGet.guard layout valid last (UniqueGet.report layout valid witness))
    yields witness

theorem UniqueGet.read (layout : StringOwn.Layout st l o c (StringReplay.methods str) str)
    (valid : Text.Valid word) (last : d = none → o.prototype = none)
    (computed : UniqueGet.answerAt o str word = some d)
    (yields : UniqueGet.Yields d v) (cfg : Input) (cx : E .t_execution_ctx) :
    UniqueGet.Exact cfg st cx l word d v := by
  have own := UniqueGet.table layout valid computed
  apply UniqueGet.exact (UniqueGet.guard layout valid last computed) yields
  cases yields with
  | none =>
    exact DataGet.absent (DataGet.string layout.ready)
      (DataGet.edge layout.ready (last rfl)) own cfg cx
  | data => exact DataGet.from_own layout.ready own cfg cx

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.UniqueGet.report
#print axioms JsProof.JSCert.Source.UniqueGet.table
#print axioms JsProof.JSCert.Source.UniqueGet.guard
#print axioms JsProof.JSCert.Source.UniqueGet.upgrade
#print axioms JsProof.JSCert.Source.UniqueGet.read
