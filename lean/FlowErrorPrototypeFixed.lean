import FlowTryDeleteBinding
import FlowForInWalk
import FlowClassOrdinarySet
import Test262ErrorPrototype

/-!
Inspect the own descriptor first. The helper's deletion attempt is an
ordinary internal operation. A separate delete expression then applies
the caller's strictness. A failed write leaves the descriptor observable
through ordinary Get.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorPrototypeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Objects.Conversion (toStringKey valueOfKey)
open ErrorPrototype (V Store ctor protoId base instanceHeap modified prototype)
open ErrorRender (text noGetters tags)
open GlobalVisibility (ascii varKey)
open Values (Text)
variable {S : Type} {w u : Heap S} {i : ObjectId} {v : V} {b : Bool} {n : Nat}

open ErrorPrototype (h Fixed)
open Objects.Deletion (remove enforce)

def descriptor (obj : ObjectId) : Code (Heap S) Objects.Descriptor :=
  .read fun state => fetch (state.node obj) fun o => fetch (o.own prototype) .done

theorem descriptor_iff : Trace (descriptor i) w (.data v false false false) w ↔ Fixed w i v := by
  rw [Trace,trace_iff,descriptor,effect]
  constructor
  · intro hit
    cases node : w.node i with
    | none => rw [node] at hit; cases hit
    | some o =>
      rw [node,fetch] at hit
      cases entry : o.own prototype with
      | none => rw [entry] at hit; cases hit
      | some d =>
        rw [entry] at hit
        cases hit
        exact ⟨o,node,entry⟩
  · rintro ⟨o,node,entry⟩
    rw [node,fetch,entry]; rfl

def erase (obj : ObjectId) := Flow.OrdinaryAccess.remove (S := S) (Q := Empty) (R := Empty)
  obj prototype

theorem erase_iff {out : Objects.Completion Bool} : Trace (erase i) w out u ↔
    Objects.Deletion.Removed w i prototype (out,u) := by
  rw [Trace,trace_iff,erase,TryDeleteComposition.remove_eq,Objects.Deletion.remove_iff]

def expression (strict : Bool) (obj : ObjectId) : Code (Heap S) (Objects.Completion Bool) :=
  (erase obj).bind fun result => .read fun t => .done (enforce strict (result,t)).1

theorem expression_eq (strict : Bool) (obj : ObjectId) (state : Heap S) :
    effect (expression strict obj) state = (remove state obj prototype).map (enforce strict) := by
  rw [expression,sequence,erase,TryDeleteComposition.remove_eq]
  rcases remove state obj prototype with _|⟨c,_⟩
  · rfl
  · cases c with
    | normal yes => cases strict <;> cases yes <;> rfl
    | _ => rfl

def Deleted (strict expected : Bool) :=
  Trace (descriptor ctor) h (.data (.object protoId) false false false) h ∧
  Trace (erase ctor) h (.normal false) h ∧
  Trace (expression strict ctor) h (if strict then .typeError else .normal expected) h ∧
  ∀ dispatch, Trace (AnnexIteration.read dispatch ctor prototype (.object ctor) 1)
    h (.normal (.object protoId)) h

theorem deleted_iff {strict : Bool} : Deleted strict b ↔ ErrorPrototype.Deleted strict b := by
  rw [Deleted,ErrorPrototype.Deleted,descriptor_iff,erase_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
  · rw [Trace,trace_iff,expression_eq]
  · exact forall_congr' fun _ => AnnexIteration.read_iff

def assign (dispatch : Objects.Calls S) (obj : ObjectId) (trial : V) :
    Code (Heap S) (Objects.Completion Bool) :=
  Flow.OrdinaryAccess.set (AnnexIteration.fire dispatch) obj prototype trial (.object obj) 1

theorem assign_iff {dispatch : Objects.Calls S} {out : Objects.Completion Bool} :
    Trace (assign dispatch i v) w out u ↔
    Objects.Set dispatch w i prototype v (.object i) 1 (out,u) := by
  rw [Trace,trace_iff,assign,implementation_eq
    (Flow.OrdinaryAccess.set_iff (AnnexIteration.models dispatch) ..),Objects.set_iff]

def Assigned :=
  Trace (descriptor ctor) h (.data (.object protoId) false false false) h ∧
  ∀ dispatch trial, Trace (assign dispatch ctor trial) h (.normal false) h ∧
    Trace (AnnexIteration.read dispatch ctor prototype (.object ctor) 1)
      h (.normal (.object protoId)) h

theorem assigned_iff : Assigned ↔ ErrorPrototype.Assigned :=
  and_congr descriptor_iff (forall_congr' fun _ => forall_congr' fun _ =>
    and_congr assign_iff AnnexIteration.read_iff)

end JsProof.Test262.ErrorPrototypeComposition
