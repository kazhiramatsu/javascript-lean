import FlowEvalMetaReject
import FlowClassPrototypeWalk
import Test262EvalMetaNormal

/-!
Re-enter the same direct eval in a call, a construction and a method.
Normal assignments update the result slot. The constructor ignores the
ordinary body's implicit undefined return and keeps the new receiver.
The method looks up its function object before evaluating its super read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalMetaComposition
open Flow.Linear
open GeneratorMeta (V key num str ascii)
open Values (Text)
open EvalScopes (Call)
open EvalMeta (Heap Frame Memory Body SiteInfo initial inner unexpected syntaxCtor targetId
  homeId methodId home mark save)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {h t u : Heap} {caller strict direct : Bool} {text name : Text} {v : V}
  {site : SiteInfo} {b : Body} {c : Call} {out : EvalResult.Completion}
open EvalMeta (Attempt Handler fault delivered reset Blocked)
variable {a other : Attempt}
open EvalMeta (methodSite afterCall allocated parent another retarget)
variable {n expected : Nat}


def ordinaryCall (caller : Bool) (text : Text) (target : V) : Code Heap (Objects.Completion V) :=
  (run ⟨.ordinary target,0⟩ caller ⟨true,text⟩).bind fun
    | .normal v => .read fun t => .write (save t v) (.done (.normal .undef))
    | _ => .blocked "ordinary call did not return normally"

theorem ordinaryCall_eq (caller : Bool) (text : Text) (target : V) (h : Heap) :
    effect (ordinaryCall caller text target) h = EvalMeta.ordinaryCall caller text target h := by
  rw [ordinaryCall,sequence,run_eq,EvalMeta.ordinaryCall]
  apply continue_eq;rintro ⟨c,t⟩
  cases c <;> rfl

def constructor (caller : Bool) (text : Text) : EvalBaseComposition.Compiled Memory :=
  fun _ => ordinaryCall caller text (.object targetId)

theorem constructor_models (caller : Bool) (text : Text) :
    EvalBaseComposition.Models (EvalMeta.constructor caller text) (constructor caller text) :=
  fun _ _ => ordinaryCall_eq ..

def construct (caller : Bool) (text : Text) : Code Heap (Objects.Completion V) :=
  .read fun h =>
    EvalBaseComposition.construct unexpected (constructor caller text) 0 targetId h.nodes.length

theorem construct_eq (caller : Bool) (text : Text) (h : Heap) :
    effect (construct caller text) h = EvalMeta.construct caller text h := by
  rw [construct,effect,EvalBaseComposition.construct_eq (constructor_models caller text)];rfl

theorem construct_iff {result} :
    Trace (construct caller text) h result t ↔
      FunctionNew.Base.Constructed unexpected (EvalMeta.constructor caller text) 0 targetId
        h.nodes.length h (result,t) := by
  rw [construct,reading]
  exact EvalBaseComposition.construct_iff (constructor_models caller text)

def methodCall (caller : Bool) (text : Text) : Code Heap Unit :=
  .read fun h =>
    (AnnexIteration.read unexpected homeId (key "method") (.object homeId) h.nodes.length).bind fun
    | .normal (.object i) =>
      require (i = methodId) <|
        (run methodSite caller ⟨true,text⟩).bind fun
          | .normal v => modify fun u => save u v
          | _ => .blocked "abrupt method call"
    | _ => .blocked "missing method object"

theorem methodCall_eq (caller : Bool) (text : Text) (h : Heap) :
    store (methodCall caller text) h = EvalMeta.methodCall caller text h := by
  rw [methodCall,store_read,store_bind,AnnexIteration.read_eq,EvalMeta.methodCall]
  apply continue_eq;rintro ⟨c,t⟩
  cases c with
  | normal v =>
    cases v with
    | object i =>
      dsimp only
      rw [store_require]
      apply continue_eq;intro _
      rw [store_bind,run_eq]
      apply continue_eq;rintro ⟨d,u⟩
      cases d <;> rfl
    | primitive | symbol => rfl
  | _ => rfl

def reparent (n : Nat) : Code Heap Unit :=
  (EvalBaseComposition.fresh (parent n)).bind fun i =>
    (Flow.PrototypeGraph.set homeId (some i)).bind fun
      | .normal true => .done ()
      | _ => .blocked "home prototype replacement failed"

theorem reparent_iff :
    Trace (reparent n) h () t ↔ Objects.Prototypes.set (h.allocate (parent n)).2 homeId
      (some (h.allocate (parent n)).1) = some (.normal true,t) := by
  rw [reparent,allocating,bind_iff]
  constructor
  · rintro ⟨status,u,change,last⟩
    have hit := (Flow.PrototypeGraph.set_iff ..).mp (Flow.VM.execution_iff.mp change)
    cases status with
    | normal ok =>
      cases ok with
      | false => cases trace_iff.mp last
      | true =>
        cases (done_iff.mp last).2
        exact hit
    | _ => cases trace_iff.mp last
  · intro changed
    exact ⟨.normal true,t,Flow.VM.execution_iff.mpr ((Flow.PrototypeGraph.set_iff ..).mpr changed),
      done_iff.mpr ⟨rfl,rfl⟩⟩

theorem changed (n : Nat) : Trace (reparent n) afterCall () (retarget n) ∧
    (retarget n).node homeId = some {home with prototype := some (another n).1} ∧
    (retarget n).node (another n).1 = some (parent n) :=
  ⟨reparent_iff.mpr (EvalMeta.changed n).1,(EvalMeta.changed n).2⟩

end JsProof.Test262.EvalMetaComposition
