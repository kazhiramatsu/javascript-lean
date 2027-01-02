import FlowWithScopeObserve
import FlowSmallStepProgress

/-!
Translate every statement and continuation in the with profile into
instructions. A source step is equivalent to a complete instruction
trace that returns the new stack and control on the new lexical store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeComposition
open WithScope
open GeneratorMeta (V str flag)
open Objects (ObjectId)
open Flow.Linear (Code effect fetch)
variable {s t : World} {m n : Machine} {k : Stack} {ctx : Context}
  {i : ObjectId} {v : V} {x : String} {r : Reference} {frame : Record}

def dispatch (k : Stack) (ctx : Context) : Stmt → Task
  | .skip | .declare _ | .declaration .. => emit k .normal
  | .seq a b => enterStmt (.next ctx b::k) ctx a
  | .put dest value => assign k ctx dest value
  | .closure dest b => closure k ctx dest b
  | .call dest ctor x => call k ctx dest ctor x
  | .eager dest name b => eager k ctx dest name b
  | .objectScope x b => enter k ctx x b
  | .once b => enterStmt (.once::k) ctx b
  | .each x y b => startFor k ctx x y b
  | .branch test b => condition ctx test (fun take _ _ =>
    if take then enterStmt k ctx b else emit k .normal)
  | .attempt b x handler => enterStmt (.handler ctx x handler::k) ctx b
  | .stop => emit k .broken
  | .raise a => atom ctx (fun v => emit k (.raised v)) a
  | .leave a => atom ctx (fun v => emit k (.returned v)) a
  | .same a b => verify k ctx a b
  | .failIf test _ => observe k ctx test
  | .probe x _ _ => unbound k ctx x

theorem dispatch_eq (b : Stmt) : outcome (dispatch k ctx b) s = WithScope.dispatch s k ctx b := by
  cases b with
  | put => exact assign_eq _ _
  | closure => exact closure_eq _ _
  | eager => exact eager_eq _ _ _
  | call => exact call_eq _ _ _
  | objectScope => exact enter_scope _ _
  | each => exact startFor_eq _ _ _
  | branch test b =>
    rw [dispatch,condition_eq,WithScope.dispatch]
    cases test.run s ctx with
    | none => rfl
    | some result => rcases result with ⟨(_|_),_,_⟩ <;> rfl
  | raise arg | leave arg =>
    rw [dispatch,atom_eq,WithScope.dispatch]
    cases s.atom ctx arg <;> rfl
  | same => exact verify_eq _ _
  | failIf => exact observe_eq _
  | probe => exact unbound_eq _
  | _ => rfl

def instruction (k : Stack) : Control → Task
  | .run ctx b => dispatch k ctx b
  | .signal e => resume e k

def advance (m : Machine) := outcome (instruction m.stack m.control) m.state

theorem advance_eq (m : Machine) : advance m = WithScope.step m := by
  rcases m with ⟨s,k,e⟩
  cases e with
  | run => exact dispatch_eq _
  | signal => exact resume_eq _

theorem microstep :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (instruction m.stack m.control) m.state)
      (Flow.VM.start (.done (n.stack,n.control)) n.state) ↔ WithScope.Step m n := by
  rw [trace_iff]
  change advance m = some n ↔ _
  rw [advance_eq]
  exact ⟨Step.byRule,fun step => by cases step; assumption⟩

def interpreter : Flow.SmallStep Machine := ⟨Machine.done,advance⟩

theorem edge_iff : interpreter.Edge m n ↔ WithScope.Step m n := by
  constructor
  · intro edge
    exact Step.byRule ((advance_eq m).symm.trans edge.advanced)
  · intro step
    refine ⟨step.active,?_⟩
    change advance m = some n
    rw [advance_eq]
    cases step
    assumption

end JsProof.Test262.WithScopeComposition
