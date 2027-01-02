import FlowCallArgumentsCell

/-!
Deletion and recreation traverse the ordinary heap before synchronizing
the exotic parameter map. A successful delete permanently breaks the
alias. A rejected deletion keeps the original parameter and heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallArgumentsComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Key)
open Objects.Assign (indexKey lengthKey)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (Frame Env enter)
open FunctionResolution (string)
open FunctionResolutionComposition (CasePlan view view_iff after next peeking accessing fetching seeing some_bind)
open CallArguments (Mode State Store make count readKey readAt start)
variable {A B S : Type} {s t u : State} {h g : Store}
  {strict : Bool} {p : CallArguments.Program}

def remove (i : Nat) : Code Store (Objects.Completion Bool) :=
  Flow.OrdinaryAccess.remove 1 (indexKey i)

theorem remove_eq (i h) :
    effect (remove i) h = Objects.Deletion.remove h 1 (indexKey i) := by
  rw [remove,implementation_eq (Flow.OrdinaryAccess.remove_iff ..),Properties.delete,
    Objects.Deletion.remove]
  cases h.node 1 <;> rfl

def synced (h : Store) (a : A) : Code State A := .read fun s =>
  fetch (h.node 1) fun o => .write ⟨h,s.param.sync (o.own (indexKey 0))⟩ (.done a)

theorem synced_eq (h) (a : A) (s) :
    effect (synced h a) s = (do pure (a,⟨h,← CallArguments.sync s.param h⟩)) := by
  rw [synced,effect,CallArguments.sync]
  cases h.node 1 <;> rfl

def erase : Code State Bool := .read fun s =>
  (isolate s.heap (remove 0)).bind fun
  | (.normal true,h) => synced h true
  | (.normal false,_) => .done false
  | _ => .blocked "unexpected argument delete exception"

theorem erase_eq (s) : effect erase s = CallArguments.erase s := by
  rw [erase,effect,sequence,isolate_eq,remove_eq,CallArguments.erase]
  rcases Objects.Deletion.remove s.heap 1 (indexKey 0) with _|⟨r,h⟩
  · rfl
  · cases r with
    | normal b => cases b <;> first | rfl | exact synced_eq ..
    | _ => rfl

def recreate (x : V) : Code State Unit := .read fun s =>
  (isolate s.heap (FunctionNewComposition.put CallArguments.inaccessible 1 (indexKey 0) x 2)).bind
    fun pair => synced pair.2 ()

theorem recreate_eq (x s) : store (recreate x) s = CallArguments.recreate s x := by
  rw [recreate,store_read,store_bind,isolate_eq,FunctionNewComposition.put,sequence,
    implementation_eq (Flow.OrdinaryAccess.set_iff (AnnexIteration.models CallArguments.inaccessible) ..),
    CallArguments.recreate]
  rcases Objects.set CallArguments.inaccessible s.heap 1 (indexKey 0) x (.object 1) 2 with _|⟨c,h⟩
  · rfl
  · cases c with
    | normal b =>
      cases b with
      | false => rfl
      | true =>
        change store (synced h ()) s = _
        rw [store,synced_eq,some_bind]
        dsimp only
        cases CallArguments.sync s.param h <;> rfl
    | _ => rfl

theorem detached {h : Store} (ok : Trace (remove 0) s.heap (.normal true) h) :
    Trace erase s true ⟨h,⟨s.param.value,false⟩⟩ := by
  rw [Trace,trace_iff,remove_eq,Objects.Deletion.remove_iff] at ok
  rw [Trace,trace_iff,erase_eq]
  exact CallArguments.gone ok

theorem independent {x : V} (off : s.param.linked = false) (wrote : Trace (recreate x) s () t) :
    t.param = s.param := by
  rw [Trace,store_trace,recreate_eq] at wrote
  exact CallArguments.independent off wrote

theorem restored (strict v w x) :
    ∃ s t u, Trace (assign w) (start strict v) () s ∧ Trace erase s true t ∧
      Trace (read (indexKey 0)) t.heap .undef t.heap ∧ Trace (recreate x) t () u ∧
      Trace (read (indexKey 0)) u.heap x u.heap ∧ t.param = ⟨w,false⟩ ∧ u.param = ⟨w,false⟩ ∧
      Trace (read lengthKey) u.heap (num 1) u.heap := by
  obtain ⟨s,t,u,write,del,empty,make,seen,a,b,len⟩ := CallArguments.restored strict v w x
  refine ⟨s,t,u,store_trace.mpr ((assign_eq ..).trans write),trace_iff.mpr ((erase_eq ..).trans del),
    ?_,store_trace.mpr ((recreate_eq ..).trans make),?_,a,b,?_⟩
  · rw [Trace,trace_iff,index_eq,empty];rfl
  · rw [Trace,trace_iff,index_eq,seen];rfl
  · rw [Trace,trace_iff,count_eq,len];rfl

end JsProof.Test262.CallArgumentsComposition
