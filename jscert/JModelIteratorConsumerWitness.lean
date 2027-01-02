import JModelIteratorConsumerAllocated

/-!
A two-object state suffices to separate the receiver relations. The loose branch can delete the constructor prototype descriptor while allocating index two. The executable branch preserves that descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorConsumerVM
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorApply (Env)
open IteratorInputs (userNext)
open IteratorPlan (hidden iterProto)
open IteratorConsumer (Mode Receiver plain mapper)
open Keyed.Constructor (nextKey valueKey)
variable {fn : ObjectId} {cls : Option ObjectId} {v : V} {recv : Receiver}

namespace Example

def initial : Memory :=
  ⟨[IteratorPlan.ctorObject 1 none,{}],⟨.suspendedStart,{}⟩⟩

def fresh : Memory := (initial.allocate {prototype := some 1}).2

def final (t : Memory) : Receiver :=
  ⟨2,userNext,t.setNode 2 {prototype := some 1,properties := [(valueKey,.fresh .undef)]}⟩

def untouched := final fresh
def overwritten := final (fresh.setNode 0 {})

theorem legacy : IteratorConsumer.Built initial .undef (some 0) overwritten := by
  apply boundary_iff.mp
  refine ⟨fresh.setNode 0 {},1,rfl,rfl,rfl,rfl,?_⟩
  rw [property_iff,Objects.set_iff]
  rfl

theorem actual : Ends (build .undef (some 0)) initial (untouched.id,untouched.fn) untouched.heap := by
  rw [build_iff]
  rfl

theorem conflict :
    overwritten.id = untouched.id ∧ overwritten.fn = untouched.fn ∧
    overwritten.heap.node 2 = untouched.heap.node 2 ∧
    overwritten.heap.node 0 ≠ untouched.heap.node 0 ∧
    ¬ Ends (build .undef (some 0)) initial (overwritten.id,overwritten.fn) overwritten.heap := by
  have ne : overwritten.heap.node 0 ≠ untouched.heap.node 0 := by
    change some ({} : Objects.Object) ≠ some (IteratorPlan.ctorObject 1 none)
    intro eq
    have hit := congrArg Objects.Object.properties (Option.some.inj eq)
    cases hit
  exact ⟨rfl,rfl,rfl,ne,fun run => ne (congrArg (fun h : Memory => h.node 0)
    (AsyncMachine.unique run actual).2)⟩

end Example

end JsProof.JSCert.Registered.IteratorConsumerVM
