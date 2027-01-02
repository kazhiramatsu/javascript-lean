import JModelIteratorClassFieldRead
import Test262IteratorLazyClass

/-!
Prototype installation and public field initialization execute separately. Reading the prototype works for every supplied getter policy, which recovers the executable data lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorClassFields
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
open IteratorClosure (Field closedKey on inspect)
open IteratorConsumerVM (static_prototype)
open IteratorLimits (construct construct_eq)
variable {f : Option Field} {c j : ObjectId} {call : Calls Cell} {v : V} {b : Option Bool}
def declare (f : Option Field) : Code Memory ObjectId :=
  FromClient.derive.bind fun c => .read fun h =>
    fetch (IteratorShape.readPrototype h c) fun p =>
      fetch (h.node p) fun o =>
        .write (h.setNode p (IteratorClosure.methods o f)) (.done c)

theorem declare_eq (f : Option Field) (h : Memory) :
    effect (declare f) h = IteratorLazy.declare h f := by
  rw [declare,sequence,FromClient.derive_eq,IteratorLazy.declare]
  apply continue_eq
  rintro ⟨c,t⟩
  rw [effect,Flow.Linear.lookup]
  apply continue_eq
  intro p
  rw [Flow.Linear.lookup]
  apply continue_eq
  intro obj
  rfl

theorem declared :
    Ends (declare f) h c t ↔ IteratorLazy.Declared h f c t := by
  rw [relation,Flow.Linear.runs_iff,declare_eq]
  refine ⟨IteratorLazy.declared,?_⟩
  rintro ⟨u,p,o,made,read,node,rfl⟩
  rw [IteratorLazy.declare,IteratorShape.derived_iff.mpr made]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [static_prototype.mp read]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [node]
  rfl

def initField (i : ObjectId) : Option Field → Code Memory Unit
  | none => .done ()
  | some f => .read fun h =>
    fetch (h.node i) fun o =>
      insist (o.extensible && (o.own closedKey).isNone) <|
        .write (h.setNode i (o.put closedKey (.fresh (on f.initial)))) (.done ())

theorem initialize_eq (i : ObjectId) (f : Option Field) (h : Memory) :
    store (initField i f) h = IteratorClosure.initializeField h i f := by
  cases f with
  | none => rfl
  | some f =>
    rw [initField,store_read,store_fetch,IteratorClosure.initializeField]
    apply continue_eq
    intro o
    rw [store_test]
    rfl

theorem initialized :
    Ends (initField i f) h () t ↔ IteratorClosure.initializeField h i f = some t := by
  rw [relation,store_iff,initialize_eq]

end JsProof.JSCert.Registered.IteratorClassFields
