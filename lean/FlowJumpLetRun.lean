import FlowJumpLetInner

/-!
The outer budget counts dispatches of its own loop head. It is
independent of the inner budget. Launch creates the first fresh
iteration cell before the initial test, even for zero iterations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpLetComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open GeneratorMeta (V num strict truth flag)
open Values (Number Text)
open JumpLet (Simple Nested Body initial shadow ticks innerResult output)
variable {s t : World} {p : Script} {r : TryFlow.Result V} {n fuel : Nat}
  {x : Block World V} {a : JumpLet.Action}

def body : JumpLet.Body → Block World V
  | .one op => simple op
  | .two op => nested op

theorem body_eq (op : JumpLet.Body) : Implements (body op) op.action := by
  cases op with
  | one op => exact simple_eq op
  | two op => exact nested_eq op

def loopX (p : Script) := loop p.limit p.body.labels (body p.body)

theorem modelX (p : Script) : Models (loopX p) (JumpLet.loop p) :=
  model (body_eq p.body) p.limit p.body.labels

def start : World := ⟨⟨.tdz,[]⟩,0,0⟩
def launch (p : Script) (fuel : Nat) :=
  copy.bind fun _ => pump (loopX p) fuel true .undef

theorem launch_eq (p : Script) (fuel : Nat) :
    effect (launch p fuel) start = (JumpLet.loop p).run fuel true .undef (initial 0) := by
  rw [launch,sequence,copy_eq]
  exact pump_eq (modelX p) fuel true .undef (initial 0)

theorem executed (ok : JumpLet.Safe p) :
    ∃ v, Execution (loopX p) (p.limit+1) true .undef (initial 0)
      (.normal (some v),output p) ∧
    ∀ fuel, effect (launch p fuel) start = if p.limit+1 ≤ fuel
      then some (.normal (some v),output p) else none := by
  obtain ⟨v,path,all⟩ := JumpLet.full ok
  exact ⟨v,(TryLoopComposition.execution_iff (modelX p)).mpr path,
    fun fuel => (launch_eq p fuel).trans (all fuel)⟩

theorem exact_outer (ok : JumpLet.Safe p) (fuel : Nat) :
    (∃ r t, Trace (launch p fuel) start r t) ↔ p.limit+1 ≤ fuel := by
  obtain ⟨v,_,all⟩ := executed ok
  constructor
  · rintro ⟨r,t,path⟩
    rw [Trace,trace_iff,all] at path
    by_cases h : p.limit+1 ≤ fuel
    · exact h
    · rw [ite_eq_right h] at path;cases path
  · intro h
    exact ⟨_,_,trace_iff.mpr ((all fuel).trans (ite_eq_left h))⟩

theorem boundary (ok : JumpLet.Safe p) (path : Trace (launch p fuel) start r t) :
    t = output p ∧ t.index = p.limit ∧ t.total = p.limit*p.body.width ∧
      t.history.locals.length = p.limit+1 ∧
      Trace (LexicalMemory.leave t.cell) t.cell.memory .referenceError t.cell.memory := by
  obtain ⟨_,_,all⟩ := executed ok
  have h := (exact_outer ok fuel).mp ⟨_,_,path⟩
  rw [Trace,trace_iff,all,ite_eq_left h] at path
  cases path
  obtain ⟨index,total,len,leave⟩ := JumpLet.final_state p
  exact ⟨rfl,index,total,len,LexicalMemory.leave_iff.mpr leave⟩

end JsProof.Test262.JumpLetComposition
