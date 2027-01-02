import FlowAnnexBarrierBlock
import Test262AnnexBarrierScope

/-!
For a statement body supplied by the caller, execute the projected
surrounding scope. The break is the control observed by the counted
loop, not an exit from the Script. Destructuring performs OrdinaryGet
on the caught object. A simple catch receives null as the binding value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexBarrierComposition
open Objects Flow.Linear AnnexBarrier
open AnnexEval (State Home V Form Block)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {home : Home} {path : List Layer} {x : AnnexEval.Name} {form : Form}
  {block : Block} {s t : State} {v : V} {strict : Bool}


variable {scope : Scope} {ctl : Control} {body : V → Code State Unit} {call : Calls Unit}

def surrounding (call : Calls Unit) (body : V → Code State Unit) : Scope → Code State Unit
  | .keyLoop n => AnnexIteration.enumerate (receiver n) 8 body
  | .valueLoop n => AnnexIteration.each (array n) body
  | .pattern =>
    (isolate emptyObject (AnnexIteration.read call 0 (key "f") (.object 0) 2)).bind fun
      | (.normal x,_) => body x
      | _ => .blocked "destructuring the catch parameter failed"
  | .simple => body (.primitive .null)
  | .block n => body (num n)
  | .switched | .counted => body .undef

theorem surrounding_eq (call : Calls Unit) (body : V → Code State Unit)
    (scope : Scope) (s : State) :
    store (surrounding call body scope) s = store (body scope.bound) s := by
  cases scope with
  | keyLoop n =>
    have one : ForIn.run ForIn.still 8 (receiver n) (ForIn.start 0) =
        some ([ascii "key"],receiver n) := rfl
    rw [surrounding,AnnexIteration.enumerate_eq one]
    rfl
  | valueLoop n =>
    obtain ⟨_,head,tail⟩ := pulls n
    rw [surrounding,AnnexIteration.each_eq head tail]
    rfl
  | pattern =>
    rw [surrounding,store_bind,isolate_eq,AnnexIteration.read_eq,
      Objects.get_iff.mp (catch_missing call)]
    rfl
  | _ => rfl

def context (call : Calls Unit) (body : V → Code State Unit) (scope : Scope) :
    Code State Control :=
  (surrounding call body scope).bind fun _ => .done scope.control

theorem context_iff : Trace (context call body scope) s ctl t ↔
    ∃ v, Surrounds scope v ctl ∧ Trace (body v) s () t := by
  rw [context,then_iff]
  constructor
  · rintro ⟨m,ran,out⟩
    obtain ⟨rfl,rfl⟩ := done_iff.mp out
    rw [Trace,store_trace,surrounding_eq] at ran
    exact ⟨_,surrounds scope,store_trace.mpr ran⟩
  · rintro ⟨v,ok,ran⟩
    obtain ⟨rfl,rfl⟩ := ok.unique
    refine ⟨_,?_,.refl⟩
    rw [Trace,store_trace,surrounding_eq]
    exact store_trace.mp ran

def unused : Calls Unit := fun _ _ _ h => (.typeError,h)

def enter (home : Home) (scope : Scope) (block : Block) : Code State Unit :=
  (context unused (execute home scope.path block) scope).bind fun
    | .normal | .breakLoop => .done ()

theorem enter_equiv :
    Trace (enter home scope block) s () t ↔
      Surrounds scope scope.bound scope.control ∧ Entered home scope.path block s t := by
  rw [enter,bind_iff]
  constructor
  · rintro ⟨c,m,ran,out⟩
    obtain ⟨v,bound,done⟩ := context_iff.mp ran
    have eq : m = t := by cases c <;> exact (done_iff.mp out).2
    subst m
    exact ⟨surrounds scope,execute_iff.mp done⟩
  · rintro ⟨bound,done⟩
    refine ⟨_,_,context_iff.mpr ⟨_,bound,execute_iff.mpr done⟩,?_⟩
    cases scope.control <;> exact .refl

end JsProof.Test262.AnnexBarrierComposition
