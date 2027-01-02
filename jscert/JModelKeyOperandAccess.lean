import JModelKeyOperandSetup
import JModelArrayLengthVM
import FlowClassReflectKey

/-!
Descriptor conversion is ordered after ToPropertyKey. The successful
definition follows the current node, writes the validated descriptor,
and returns the original target. A lookup materializes a fresh object
only when there is an own property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.KeyArgument
open Test262 Test262.KeyOperand
open Objects (ObjectId Heap Key)
open Flow.Linear (Code machine insist insisting fetch fetching)
open AsyncMachine (Ends)
variable {h t u : KeyOperand.World} {xs ys : List KeyOperand.Setup}
  {i j : ObjectId} {k : Key} {x : KeyOperand.V} {c : KeyOperand.Call}
  {req : KeyOperand.Request} {ans : KeyOperand.Answer}
  {p : KeyOperand.Program} {strict : Bool} {src : String}

abbrev Expr (A : Type) := Code KeyOperand.World (Objects.Completion A)

def describe (j : ObjectId) : Expr Objects.Properties.Fields :=
  Flow.Reflected.fields hooks (ArrayLengthVM.fire noAccessors) (.object j)

theorem described {f : Objects.Properties.Fields} :
    Flow.Runs machine (describe j) h (.normal f) t ↔
    Objects.Properties.Converts hooks j h.nodes.length h {} Objects.Properties.order
      (.normal f,t) :=
  (Flow.Reflected.fields_iff (sys := machine) (hooks := hooks)
    (ArrayLengthVM.dispatched noAccessors) (.object j)).trans Objects.Properties.convert_iff

def install (i : ObjectId) (k : Key) (fields : Objects.Properties.Fields) :
    Expr KeyOperand.V :=
  .read fun h =>
    fetch (h.node i) fun o =>
      fetch (Objects.Properties.define o k fields) fun result =>
        .write (h.setNode i result) (.done (.normal (.object i)))

def access (i : ObjectId) (k : Key) : Option ObjectId → Expr KeyOperand.V
  | none => Flow.ObjectEffect.lift fun h => IntrinsicOwn.getOwnDescriptor h i proto k
  | some j => (describe j).bind fun
      | .normal f => install i k f
      | _ => .blocked "Descriptor conversion failed."

theorem accessed {d : Option ObjectId} :
    Flow.Runs machine (access i k d) h ans t ↔ Access i k h d (ans,t) := by
  cases d with
  | none => exact Flow.Runs.action_iff.trans (KeyOperand.access_iff (d := none))
  | some j =>
    rw [access,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨res,s,read,next⟩
      cases res with
      | normal f =>
        change Flow.Runs machine (install _ _ _) s _ t at next
        rw [install,Flow.Runs.read_iff,fetching] at next
        obtain ⟨o,node,tail⟩ := next
        obtain ⟨result,defined,done⟩ := fetching.mp tail
        obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp (Flow.Runs.write_iff.mp done)
        exact .define (described.mp read) node (Objects.Properties.define_iff.mp defined)
      | _ => cases next
    · intro ran
      cases ran with
      | define read node defined =>
        exact ⟨_,_,described.mpr read,.read (fetching.mpr
          ⟨_,node,fetching.mpr ⟨_,Objects.Properties.define_iff.mpr defined,.write .done⟩⟩)⟩

theorem implemented {d : Option ObjectId} :
    Flow.Effect.Implements machine (access i k d) (fun h => KeyOperand.access i k h d) :=
  fun {_ _ _} => accessed.trans KeyOperand.access_iff.symm

end JsProof.JSCert.Registered.KeyArgument
