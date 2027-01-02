import FlowIfChoiceExpression
import Test262IfChoiceCheck

/-!
Each operand is evaluated once. Increment rejects overflow before
mutating the counter. Every caught harness failure remains visible to
the enclosing statement, even when the handler completes normally.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IfChoiceComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open IfChoice (Store Scope V Wrapper Body Leaf Stmt)
open GeneratorMeta (truth flag num key)
variable {s t : Store} {scope : Scope} {e : IfChoice.Expr} {p : Stmt} {r : TryFlow.Result V}

def raising (test : Bool) : Code Store (TryFlow.Result V) :=
  (allocate {prototype := some ObjectBox.Brand.ordinary.prototype}).bind fun i =>
    .read fun h => .write {h with failed := if test then h.failed+1 else h.failed}
      (.done (.thrown (.object i)))

def leaf (scope : Scope) : Leaf → Code Store (TryFlow.Result V)
  | .empty => .done (.normal none)
  | .declare n => .read fun s => .write {s with counter := some n} (.done (.normal none))
  | .assign n => .read fun s => fetch s.counter fun _ =>
    .write {s with counter := some n} (.done (.normal (some (num n))))
  | .increment => .read fun s => fetch s.counter fun n => insist (decide (n+1 ≤ 2^53))
    (.write {s with counter := some (n+1)} (.done (.normal (some (num n)))))
  | .fail => raising true
  | .unbound => raising false
  | .expression e => (probe scope e).bind fun
    | .ok x => .done (.normal (some x))
    | .error x => .done (.thrown x)

theorem leaf_eq (scope a s) : effect (leaf scope a) s = IfChoice.Leaf.act scope a s := by
  cases a with
  | empty | declare | fail | unbound => rfl
  | assign n => rw [leaf,effect,Flow.Linear.lookup,IfChoice.Leaf.act];rfl
  | increment =>
    rw [leaf,effect,IfChoice.Leaf.act]
    apply lookup_eq
    intro n
    rw [test];rfl
  | expression e =>
    rw [leaf,sequence,probe_eq,IfChoice.Leaf.act,IfChoice.asStatement]
    apply continue_eq
    rintro ⟨v,t⟩; cases v <;> rfl

abbrev Block := Scope → Code Store (TryFlow.Result V)

def catcher (b : Block) (x : V) : Code Store (TryFlow.Result V) :=
  .read fun s => .write {s with caught := x::s.caught} (b (some x))

def build : Stmt → Block
  | .simple a => fun scope => leaf scope a
  | .seq a b => fun scope => TryFlowComposition.follow (build a scope) (build b scope)
  | .branch e a b => fun scope => .read fun s =>
    .write (IfChoice.enter s) (select .undef truth (probe scope e) (build a scope) (build b scope))
  | .attempt a b => fun scope =>
    TryFlowComposition.protect .undef (build a scope) (some (catcher (build b))) none

theorem build_eq (p scope s) : effect (build p scope) s = IfChoice.compile p scope s := by
  induction p generalizing scope s with
  | simple a => exact leaf_eq scope a s
  | seq a b first next =>
    rw [build,TryFlowComposition.follow_eq (first scope) (next scope),
      IfChoice.compile,TryFlowComposition.append,IfChoice.sequence]
    apply continue_eq
    rintro ⟨r,u⟩
    cases r with
    | normal slot => cases slot <;> rfl
    | _ => rfl
  | branch e a b yes no =>
    exact select_eq (probe_eq scope e) (yes scope) (no scope) .undef truth (IfChoice.enter s)
  | attempt a b body handler =>
    rw [build,IfChoice.compile,IfChoice.attempt]
    refine TryFlowComposition.protect_eq (body scope) ?_ ?_ _ _
    · intro x u
      exact handler (some x) {u with caught := x::u.caught}
    · exact trivial

theorem build_iff : Trace (build p scope) s r t ↔ IfChoice.compile p scope s = some (r,t) := by
  rw [Trace,trace_iff,build_eq]

theorem safe (run : Trace (build p scope) s r t) : s.failed ≤ t.failed :=
  IfChoice.safe p scope s (r,t) (build_iff.mp run)

theorem clean_prefix {q : Stmt} {v : Option V} {u : Store}
    (first : Trace (build p scope) s (.normal v) u)
    (all : Trace (build (.seq p q) scope) s r t) (clean : t.failed = 0) : u.failed = 0 :=
  IfChoice.failed_prefix (q := q) (out := (r,t)) (build_iff.mp first) (build_iff.mp all) clean

end JsProof.Test262.IfChoiceComposition
