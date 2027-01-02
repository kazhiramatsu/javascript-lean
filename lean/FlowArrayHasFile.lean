import FlowArrayHasSetup

/-! Two views of one execution. The complete search fixes its final
heap and exact key list. The prefix and suffix traces expose the write
performed by fromIndex and each false trap without changing that heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHasComposition
open ArrayHas
open GeneratorMeta (V flag num key)
open IteratorCells.Id (source arrayCtor arrayProto)
open Objects (Heap ObjectId Key)
open Objects.Assign (lengthKey indexKey)
open Objects.Iteration
open Flow.Linear (Code effect machine require fetch)
variable {p : ArrayHas.Program} {h t : Memory} {k : Key}
open Objects.ArraySearch (Trail schedule)
variable {helper strict : Bool} {tr : Trail Events}

def Completed (p : ArrayHas.Program) (h t : Memory) (tr : Trail Events) : Prop :=
  Ready p h ∧ (∀ mode, Shrinks mode h t) ∧
  TypedIntrinsic.Read ArraySize.inert t source lengthKey t.nodes.length (.normal (num 0)) t ∧
  Captured p h t ∧ Scanned p h tr ∧ tr.result = .normal none ∧
  tr.keys = schedule p.query.window 0 p.input.length ∧
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (walk tr.keys) t) (Flow.VM.start (.done ()) tr.heap) ∧
  tr.heap.nodes = t.nodes ∧ tr.heap.extra = (tr.keys.map indexKey).reverse

theorem completed_iff : Completed p h t tr ↔ Complete p h t tr := by
  rw [Completed,ready_iff,TypedIntrinsic.trace_iff,captured_iff,scanned_iff,
    Flow.VM.execution_iff,walk_iff]
  constructor
  · rintro ⟨⟨a,b⟩,writes,get,prep,⟨searches,_⟩,rest⟩
    exact ⟨a,b,fun mode => shrinks_iff.mp (writes mode),get,prep,searches,rest⟩
  · intro complete
    have room := (Objects.ArraySearch.run_iff.mp (fully_scanned complete).2).2
    obtain ⟨a,b,writes,get,prep,searches,rest⟩ := complete
    exact ⟨⟨a,b⟩,fun mode => shrinks_iff.mpr (writes mode),get,prep,⟨searches,room⟩,rest⟩

def Checked (helper : Bool) (p : ArrayHas.Program) : Prop :=
  helper = true ∧ ∃ h t tr, Completed p h t tr

theorem checked_iff : Checked helper p ↔ Passed helper p := by
  constructor
  · rintro ⟨ok,h,t,tr,run⟩
    exact ⟨ok,h,t,tr,completed_iff.mp run⟩
  · rintro ⟨ok,h,t,tr,orig⟩
    exact ⟨ok,h,t,tr,completed_iff.mpr orig⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked helper p

theorem pass_iff {effective : String} :
    Pass helper strict effective ↔ ArrayHas.Pass helper strict effective := by
  constructor
  · rintro ⟨ts,p,lex,read,ok⟩
    exact ⟨ts,p,lex,read,checked_iff.mp ok⟩
  · rintro ⟨ts,p,lex,read,ok⟩
    exact ⟨ts,p,lex,read,checked_iff.mpr ok⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify helper p = true) (mode : Bool) : Pass helper mode (script mode src) :=
  pass_iff.mpr (ArrayHas.passBoth bind comment lex read checked mode)

end JsProof.Test262.ArrayHasComposition
