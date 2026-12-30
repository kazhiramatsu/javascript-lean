import Test262IntlTargetRealm
import ObjectDenseApply
import ObjectReflectConstruct

/-!
Reflect.construct checks the constructor pair and obtains its argument list through ordinary reads of a dense array. Use the forwarding theorem so the executable certificate need not traverse these same fields twice.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Intl (Service Request)
open IntlConstruction (calls ctor languageOptions)
open ArrayCallback.Dense (buffer base)
open GeneratorMeta (ascii)

structure Arguments where
  heap : Store
  values : List V

def arguments (h : Store) : Request → Arguments
  | .omitted => ⟨h,[]⟩
  | .tag label => ⟨h,[.primitive (.text (ascii label))]⟩
  | .language =>
    let (i,t) := h.allocate languageOptions
    ⟨t,[.undef,.object i]⟩

def Arguments.staged (a : Arguments) :=
  a.heap.allocate (buffer (some arrayProto) a.values)

theorem short (h : Store) (r : Request) :
    (arguments h r).values.length ≤ Arrays.maxLength := by
  cases r with
  | omitted => exact Nat.zero_le _
  | tag => exact (by decide : 1 ≤ Arrays.maxLength)
  | language => exact (by decide : 2 ≤ Arrays.maxLength)

def enabled : Reflection.Construct.Enabled Unit :=
  fun _ i => decide (i = ctor ∨ i = target)

theorem selected (h : Store) :
    Reflection.Construct.select enabled h (.object ctor) (some (.object target)) =
      some (ctor,target) := rfl

def build (foreign : Bool) (s : Service) (r : Request) (expected : List V) :
    BoundForward.Build Unit := fun h i xs n => do
  guard (i = ctor ∧ xs = expected ∧ n = target)
  Intl.construct (operations foreign) choose s r n h

def Forwarded (foreign : Bool) (s : Service) (r : Request) (a : Arguments)
    (i : ObjectId) (t : Store) :=
  Reflection.Construct.run enabled (base calls) a.values.length
    (build foreign s r a.values) a.staged.2 (.object ctor) (.object a.staged.1)
      (some (.object target)) = some (.normal (.object i),t)

theorem forwarded {foreign s r} {a : Arguments} {i t} (small : a.values.length ≤ Arrays.maxLength)
    (ok : Intl.construct (operations foreign) choose s r target a.staged.2 = some (.normal i,t)) :
    Forwarded foreign s r a i t := by
  have node : a.staged.2.node a.staged.1 = some (buffer (some arrayProto) a.values) :=
    a.heap.node_allocate (buffer (some arrayProto) a.values)
  have gathered := FunctionDispatch.DenseApply.collected calls node small
  have made : build foreign s r a.values a.staged.2 ctor a.values target = some (.normal i,t) := by
    unfold build
    rw [guard,ite_eq_left (And.intro rfl (And.intro rfl rfl))]
    exact ok
  unfold Forwarded
  rw [Reflection.Construct.collected (selected a.staged.2) gathered,made]
  rfl

end JsProof.Test262.IntlTarget
