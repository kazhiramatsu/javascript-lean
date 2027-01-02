import FlowErrorCreateUpdate

/-!
Create the descriptor destination with a fresh prototype. Its parent,
identity and post-commit heap are produced by the plan. Projection uses
the inherited method read required by Witness. The Boolean checker also
fixes the origin and attributes of that method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorCreateCopyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Values (Text Datum)
open Objects.Enumerate (Created onlyNames)
open ErrorReceiverBag (key V Memory Events handler)
open ErrorReceiverBagComposition (assign getter fire assign_iff getter_iff dispatches)
open ErrorCreateCopy (Layout setter start newItem literal)
open Flow.OrdinaryAccess (fresh)
variable {h t : Memory} {i j : ObjectId} {k : Key} {s : Text}
  {p : ErrorCreateCopy.Program} {l : Layout} {o : Objects.Object}

def create (parent : ObjectId) : Code Memory ObjectId :=
  (Flow.DescriptorEffect.create (handler 20) (fire 20) (some parent) (some 17)).bind fun
  | .normal (.object id) => .done id
  | _ => .blocked "expected a new Object.create result"

theorem create_iff : Trace (create j) h i t ↔
    Objects.Creation.Creates (handler 20) h (some j) (some 17) (.normal (.object i),t) := by
  rw [create,bind_iff]
  constructor
  · rintro ⟨status,w,made,seen⟩
    rw [Trace,trace_iff] at seen
    split at seen
    · cases seen; exact (Flow.DescriptorEffect.created (dispatches 20)).mp made
    · cases seen
  · intro made; exact ⟨_,_,(Flow.DescriptorEffect.created (dispatches 20)).mpr made,
      done_iff.mpr ⟨rfl,rfl⟩⟩

def run (p : ErrorCreateCopy.Program) : Code Memory (ObjectId × ObjectId) :=
  (prepare p).bind fun _ =>
  (add p).bind fun _ =>
  (fresh EnumerateOwnFlag.fresh).bind fun parent =>
  (create parent).bind fun id =>
  .done (parent,id)

def Built (p : ErrorCreateCopy.Program) (l : Layout) (j i : ObjectId) (t : Memory) :=
  ∃ h u m,
    Objects.OwnNames.Passed ErrorCreateCopy.arrays (ErrorCreateCopy.update p) (start p l) 17 h ∧
    ErrorCreateCopy.Added p h u ∧ u.allocate EnumerateOwnFlag.fresh = (j,m) ∧
    Objects.Creation.Creates (handler 20) m (some j) (some 17) (.normal (.object i),t)

theorem run_iff : Trace (run p) (start p l) (j,i) t ↔ Built p l j i t := by
  rw [run,then_iff]
  constructor
  · rintro ⟨h,prepared,tail⟩
    obtain ⟨u,added,next⟩ := then_iff.mp tail
    obtain ⟨parent,m,allocated,step⟩ := bind_iff.mp next
    obtain ⟨id,_,made,done⟩ := bind_iff.mp step
    obtain ⟨pair,rfl⟩ := done_iff.mp done
    cases pair
    exact ⟨h,u,m,prepare_iff.mp prepared,add_iff.mp added,
      fresh_iff.mp allocated,create_iff.mp made⟩
  · rintro ⟨h,u,m,prepared,added,allocated,made⟩
    exact ⟨h,prepare_iff.mpr prepared,then_iff.mpr ⟨u,add_iff.mpr added,
      bind_iff.mpr ⟨j,m,fresh_iff.mpr allocated,bind_iff.mpr
        ⟨i,t,create_iff.mpr made,done_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩⟩

theorem determined {other : ObjectId × ObjectId} {u : Memory}
    (done : Built p l j i t) (another : Trace (run p) (start p l) other u) :
    (j,i) = other ∧ t = u := unique (run_iff.mpr done) another

def Witness (p : ErrorCreateCopy.Program) (l : Layout) :=
  ∃ j i t o, Trace (run p) (start p l) (j,i) t ∧ t.node i = some o ∧
    Trace (AnnexIteration.read ArraySize.inert i (key "hasOwnProperty") (.object i) 4)
      t (.normal (.object 18)) t ∧
    o.prototype = some j ∧ (o.own p.k).isSome = p.owned ∧
    o.own p.k = some p.kind.entry ∧ o.own (key "stack") = none ∧
    o.own (key "message") = none ∧ t.extra = p.kind.log l

theorem witness_iff : Witness p l ↔ ErrorCreateCopy.Witness p l := by
  constructor
  · rintro ⟨j,i,t,o,path,node,found,observed⟩
    obtain ⟨h,u,m,made,added,alloc,defined⟩ := run_iff.mp path
    exact ⟨h,u,j,m,i,t,o,made,added,alloc,defined,node,AnnexIteration.read_iff.mp found,observed⟩
  · rintro ⟨h,u,j,m,i,t,o,made,added,alloc,defined,node,found,observed⟩
    exact ⟨j,i,t,o,run_iff.mpr ⟨h,u,m,made,added,alloc,defined⟩,node,
      AnnexIteration.read_iff.mpr found,observed⟩

end JsProof.Test262.ErrorCreateCopyComposition
