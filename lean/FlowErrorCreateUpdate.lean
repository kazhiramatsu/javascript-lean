import FlowErrorCreateNames
import FlowLinearGuard

/-!
Snapshot the keys before any callback. Every callback allocates
a descriptor and assigns to the original Error. The assignment may
instead invoke the host extension setter. In either case the private
names array must still be unmodified.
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

def update (p : ErrorCreateCopy.Program) : Step Events
  | _,.text name => .read fun w =>
    (fresh (newItem p)).bind fun j =>
    (assign setter (.string name) (.object j)).bind fun _ =>
      .read fun u => insist (decide (u.node 23 = w.node 23)) (.done ())
  | _,_ => .blocked "non-string key in name list"

theorem implements_update (p : ErrorCreateCopy.Program) :
    Implements (update p) (ErrorCreateCopy.update p) := by
  intro n x w
  cases x with
  | text =>
    rw [update,store_read,store_bind,fresh,effect,effect,effect,ErrorCreateCopy.update]
    dsimp only [Bind.bind,Option.bind]
    rw [store_then,ErrorReceiverBagComposition.assign_eq]
    apply continue_eq
    intro t
    rw [store_read,store_test]
    rfl
  | _ => rfl

def prepare (p : ErrorCreateCopy.Program) : Code Memory Unit :=
  visit ErrorCreateCopy.arrays (update p) 17

theorem prepare_iff : Trace (prepare p) (start p l) () t ↔
    Objects.OwnNames.Passed ErrorCreateCopy.arrays (ErrorCreateCopy.update p) (start p l) 17 t :=
  visit_iff (ErrorCreateCopy.anchor p l).1 (implements_update p)

theorem fresh_iff :
    Trace (fresh o) h i t ↔ h.allocate o = (i,t) := by
  rw [Trace,trace_iff,fresh,effect,effect,effect,Option.some.injEq]

def add (p : ErrorCreateCopy.Program) : Code Memory Unit :=
  match p.kind with
  | .getter _ =>
    (getter p.k).bind fun
    | .normal (.object 17) => .done ()
    | _ => .blocked "expected original receiver from DefineProperty"
  | .assign n => (fresh (literal n)).bind fun ref =>
    assign ArraySize.inert p.k (.object ref)

theorem add_iff : Trace (add p) h () t ↔ ErrorCreateCopy.Added p h t := by
  rw [add,ErrorCreateCopy.Added]
  cases p.kind with
  | getter b =>
    rw [bind_iff]
    constructor
    · rintro ⟨out,u,defined,result⟩
      rw [Trace,trace_iff] at result
      split at result
      · cases result; exact getter_iff.mp defined
      · cases result
    · intro defined; exact ⟨_,_,getter_iff.mpr defined,done_iff.mpr ⟨rfl,rfl⟩⟩
  | assign n =>
    exact bind_iff.trans (exists_congr fun _ => exists_congr fun _ =>
      and_congr fresh_iff assign_iff)

end JsProof.Test262.ErrorCreateCopyComposition
