import FlowEvalObject
import Test262LexicalDynamicEval

/-!
Binding declaration and assignment on the frame projected by the
dynamic lexical profiles. The local arguments slot takes precedence.
Ordinary global operations preserve existing attributes and block
invalid writes. The empty result of a declaration differs from undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalDynamicComposition
open Flow.Linear
open GeneratorMeta (V key num)
open Objects (Object)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff declare declare_eq lift_store)
open LexicalDynamic (Frame Statement Restricted localName freshRealm intrinsic mapped created)
variable {s t : Frame} {g : Object} {x : Restricted} {act : Statement}
  {v : V} {slot : Option V} {direct caller deletable : Bool}


def global : Projection Object Frame :=
  projection Frame.global (fun s g => {s with global := g})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def bindVar (x : Restricted) (deletable : Bool) : Code Frame Unit :=
  .read fun s => if localName x s then .done ()
    else global.lift id (declare (key x.name) deletable)

def assign (x : Restricted) (v : V) : Code Frame Unit :=
  .read fun s => if localName x s then .write {s with arguments := some v} (.done ())
    else global.lift id (EvalObject.put (key x.name) v)

theorem bindVar_eq (x : Restricted) (deletable : Bool) (s : Frame) :
    store (bindVar x deletable) s = LexicalDynamic.bindVar s x deletable := by
  rw [bindVar,store_read,LexicalDynamic.bindVar]
  cases localName x s with
  | true => rfl
  | false =>
    rw [ite_eq_right Bool.false_ne_true,lift_store,declare_eq]
    dsimp only [global,projection]
    cases LexicalDynamic.declare s.global (key x.name) deletable <;> rfl

theorem assign_eq (x : Restricted) (v : V) (s : Frame) :
    store (assign x v) s = LexicalDynamic.setValue s x v := by
  rw [assign,store_read,LexicalDynamic.setValue]
  cases localName x s with
  | true => rfl
  | false =>
    rw [ite_eq_right Bool.false_ne_true,lift_store,EvalObject.put_eq]
    dsimp only [global,projection]
    cases LexicalDynamic.put s.global (key x.name) v <;> rfl

def step (deletable : Bool) : Statement → Code Frame (Option V)
  | .bare x => (bindVar x deletable).bind fun _ => .done none
  | .assign x n => (assign x (num n)).bind fun _ => .done (some (num n))

theorem step_eq (deletable : Bool) (act : Statement) (s : Frame) :
    effect (step deletable act) s = LexicalDynamic.step deletable act s := by
  cases act with
  | bare x =>
    rw [step,sequence,store_effect,bindVar_eq,LexicalDynamic.step]
    cases LexicalDynamic.bindVar s x deletable <;> rfl
  | assign x n =>
    rw [step,sequence,store_effect,assign_eq,LexicalDynamic.step]
    cases LexicalDynamic.setValue s x (num n) <;> rfl

theorem step_iff : Trace (step deletable act) s slot t ↔
    LexicalDynamic.Step deletable s act slot t := by
  rw [Trace,trace_iff,step_eq,LexicalDynamic.step_iff]

end JsProof.Test262.LexicalDynamicComposition
