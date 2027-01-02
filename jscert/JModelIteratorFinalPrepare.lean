import JModelIteratorClassFieldAllocate
import JModelIteratorObservedHelper
import Test262IteratorRelease

/-!
Allocate the receiver from the declared class, then install any flag or counter. An optional initial assertion must run on that exact receiver and its updated heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFinalizers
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
open IteratorRelease (Spec Finalizer Reading Event Block countKey)
open IteratorPlan (Apply)
open IteratorObserved (Field Fields Received Failed Created)
open IteratorClosure (on closedKey)
open ArrayCallback (indexValue)
variable {f : Finalizer} {a : Apply} {b : Block} {spec : Spec} {c j : ObjectId}
  {q : Request} {fixed : Bool} {reading : Reading} {e : Event} {events : List Event}
  {s u z : IteratorRelease.State} {p : IteratorRelease.Program}
open IteratorClassFields (create create_eq initField initialize_eq)
open IteratorRelease (fields make inspect initial Inspected)

def populate (i : ObjectId) : Finalizer → Code Memory Unit
  | .absent => .done ()
  | .flag f _ => initField i (some f)
  | .count => .read fun h =>
    fetch (h.node i) fun obj =>
      insist (obj.extensible && (obj.own countKey).isNone)
        (.write (h.setNode i (obj.put countKey (.fresh (indexValue 0)))) (.done ()))

theorem populate_eq (h : Memory) (i : ObjectId) (f : Finalizer) :
    store (populate i f) h = fields h i f := by
  cases f with
  | absent => rfl
  | flag f _ => exact initialize_eq i (some f) h
  | count =>
    rw [populate,store_read,store_fetch,fields]
    apply continue_eq
    intro obj
    rw [store_test]
    rfl

def instanceOfClass (c : ObjectId) (f : Finalizer) : Code Memory ObjectId :=
  (create c none).bind fun i => (populate i f).bind fun _ => .done i

theorem make_iff : Ends (instanceOfClass c f) h i t ↔ make h c f = some (i,t) := by
  rw [instanceOfClass,AsyncMachine.bind]
  constructor
  · rintro ⟨j,w,made,last⟩
    obtain ⟨⟨⟩,next,set,done⟩ := AsyncMachine.bind.mp last
    obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp (relation.mp done)
    rw [relation,Flow.Linear.runs_iff,create_eq] at made
    rw [relation,store_iff,populate_eq] at set
    rw [make,made]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [set]
    rfl
  · intro ok
    obtain ⟨⟨j,w⟩,made,last⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨next,set,done⟩ := Assign.bind_some_iff.mp last
    cases done
    refine ⟨i,w,Flow.Linear.trace_iff.mpr ((create_eq _ _ _).trans made),
      AsyncMachine.bind.mpr ⟨(),t,?_,relation.mpr .done⟩⟩
    rw [relation,store_iff,populate_eq]
    exact set

def Read (fixed : Bool) (h : Memory) (i : ObjectId) (r : Reading) :=
  ∀ call : Calls Cell, Field fixed call h i (key r.name) (.primitive r.datum)

theorem read_iff : Read false h i reading ↔ Inspected h i reading :=
  ⟨fun all op => IteratorObserved.property_iff.mp (all op),
   fun all op => IteratorObserved.property_iff.mpr (all op)⟩

theorem read_checked : Read true h i reading ↔ inspect h i reading = true := by
  rw [inspect,decide_eq_true_iff]
  exact ⟨fun all => IteratorObserved.data_iff.mp (all IteratorTrace.call),
    fun hit _ => IteratorObserved.data_iff.mpr hit⟩

def Before (fixed : Bool) (h : Memory) (i : ObjectId) (b : Block) :=
  ∀ r, b.before = some r → Read fixed h i r

theorem before_iff : Before true h i b ↔ initial h i b.before = true := by
  unfold Before
  cases b.before with
  | none => exact ⟨fun _ => rfl,fun _ _ bad => (by cases bad)⟩
  | some r => exact ⟨fun ok => read_checked.mp (ok r rfl),fun ok _ eq =>
      (by cases eq; exact read_checked.mpr ok)⟩

end JsProof.JSCert.Registered.IteratorFinalizers
