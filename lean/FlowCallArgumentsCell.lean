import FlowFunctionResolutionCase
import Test262CallArguments

/-!
Reads of the clean arguments array and its lengths use ordinary property
operations. Variable assignment updates the physical descriptor only
while the parameter map records a live association.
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

def access (i : ObjectId) (k : Key) (fuel : Nat) : Code Store V :=
  FunctionNewComposition.read CallArguments.inaccessible i k fuel

theorem access_eq (i k fuel h) : effect (access i k fuel) h =
    (do
      let (.normal v,_) ← Objects.get CallArguments.inaccessible h i k (.object i) fuel | none
      pure (v,h)) := by
  rw [access,FunctionNewComposition.read,sequence,AnnexIteration.read_eq,Objects.get]
  cases Objects.search h i k fuel with
  | none => rfl
  | some hit =>
    cases hit with
    | none => rfl
    | some o =>
      dsimp only [Option.map]
      cases o.descriptor with
      | data => rfl
      | accessor get _ _ _ => cases get <;> rfl

def read (k : Key) : Code Store V := access 1 k 2

theorem read_eq (k h) : effect (read k) h = (readKey h k).map (fun v => (v,h)) := by
  rw [read,access_eq,readKey]
  rcases Objects.get CallArguments.inaccessible h 1 k (.object 1) 2 with _|⟨r,t⟩
  · rfl
  · cases r <;> rfl

theorem index_eq (i h) : effect (read (indexKey i)) h = (readAt h i).map (fun v => (v,h)) :=
  read_eq ..

theorem count_eq (h) : effect (read lengthKey) h = (count h).map (fun v => (v,h)) := read_eq ..

def atHeap (h : Store) (k : Key) : Code S V :=
  (isolate h (read k)).bind fun hit => .done hit.1

theorem atHeap_eq (h k) (s : S) :
    effect (atHeap h k) s = (readKey h k).map (fun v => (v,s)) := by
  rw [atHeap,sequence,isolate_eq,read_eq]
  cases readKey h k <;> rfl

def assign (v : V) : Code State Unit := .read fun s =>
  if s.param.linked then
    fetch (s.heap.node 1) fun o =>
      fetch (o.own (indexKey 0)) fun
      | .data _ true e c =>
        .write ⟨s.heap.setNode 1 (o.put (indexKey 0) (.data v true e c)),⟨v,true⟩⟩ (.done ())
      | _ => .blocked "mapped slot must be a writable data property"
  else .write ⟨s.heap,⟨v,false⟩⟩ (.done ())

theorem assign_eq (v s) : store (assign v) s = CallArguments.assign s v := by
  rw [assign,store_read,CallArguments.assign]
  split
  · apply store_lookup; intro o
    apply store_lookup; intro d
    cases d with
    | data _ w _ _ => cases w <;> rfl
    | accessor => rfl
  · rfl

theorem mapped (strict v w) :
    ∃ t, Trace (assign w) (start strict v) () t ∧ t.param = ⟨w,!strict⟩ ∧
      Trace (read (indexKey 0)) t.heap (if strict then v else w) t.heap ∧
      Trace (read lengthKey) t.heap (num 1) t.heap := by
  obtain ⟨t,ok,cell,arg,len⟩ := CallArguments.parameter_write strict v w
  refine ⟨t,store_trace.mpr ((assign_eq ..).trans ok),cell,?_,?_⟩
  · rw [Trace,trace_iff,index_eq,arg];rfl
  · rw [Trace,trace_iff,count_eq,len];rfl

end JsProof.Test262.CallArgumentsComposition
