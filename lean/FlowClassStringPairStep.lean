import FlowClassStringPairCompare
import FlowSeries

/-! Both reads and the comparison use a single evolving heap. Only
    the surrounding statement can write the bindings or completion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPair.PairFlow
open Objects (Key)
open Flow.Linear (effect sequence machine fetch insist isolate)
open Flow.Linear.Query (Reads)
open StringScripts (World State)
open StringScripts.StringFlow (Code V fire fires)
open GeneratorMeta (key num)
open StringCreation.CreationFlow (call call_iff kind kind_reads verify verify_effect)

def guardPair (e : StringPair.Env) (left : Operand) (op : Comparison)
    (right : Operand) : Code Unit :=
  (value e left).bind fun a => (value e right).bind fun b => comparePair a b op

theorem order {e l op r h u} :
    Flow.Runs machine (guardPair e l op r) h () u ↔
      ∃ a s b t, Obtained e h l (a,s) ∧ Obtained e s r (b,t) ∧ Compared t a b op u := by
  rw [guardPair,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,rest⟩
    obtain ⟨_,_,second,last⟩ := Flow.Runs.bind_iff.mp rest
    exact ⟨_,_,_,_,obtained.mp first,obtained.mp second,compared.mp last⟩
  rintro ⟨_,_,_,_,first,second,last⟩
  exact ⟨_,_,obtained.mpr first,.bind (obtained.mpr second) (compared.mpr last)⟩

def row (x : Statement) : Flow.Linear.Code Frame Unit := .read fun f =>
  match x with
  | .declare n rhs => (isolate f.heap (initialValue rhs)).bind fun out =>
      .write (f.store n out) (.done ())
  | .ensure l op r => (isolate f.heap (guardPair f.bindings l op r)).bind fun out =>
      .write (f.guarded out.2) (.done ())

theorem row_iff {x f t} : Flow.Runs machine (row x) f () t ↔ Step f x t := by
  rw [row,Flow.Runs.read_iff]
  constructor
  · intro ran
    cases x with
    | declare n rhs =>
      obtain ⟨⟨_,_⟩,_,first,last⟩ := Flow.Runs.bind_iff.mp ran
      obtain ⟨got,rfl⟩ := Flow.Linear.isolate_iff.mp first
      cases Flow.Runs.write_iff.mp last
      exact .declare (initialized.mp got)
    | ensure l op r =>
      obtain ⟨⟨_,_⟩,_,first,last⟩ := Flow.Runs.bind_iff.mp ran
      obtain ⟨got,rfl⟩ := Flow.Linear.isolate_iff.mp first
      cases Flow.Runs.write_iff.mp last
      obtain ⟨_,_,_,_,left,right,ok⟩ := order.mp got
      exact .ensure left right ok
  intro step
  cases step with
  | declare made =>
    exact .bind (Flow.Linear.isolate_iff.mpr ⟨initialized.mpr made,rfl⟩) (.write .done)
  | ensure left right ok =>
    exact .bind (Flow.Linear.isolate_iff.mpr
      ⟨order.mpr ⟨_,_,_,_,left,right,ok⟩,rfl⟩) (.write .done)

end JsProof.Test262.StringPair.PairFlow
