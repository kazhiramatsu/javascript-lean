import JModelIteratorClassFieldDeclare

/-!
Recover the exact state immediately after allocation. Constructor exclusion, prototype lookup and the heap extension constrain every older node.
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
def instanceAt (c : ObjectId) : Code Memory ObjectId :=
  (construct c).bind fun
    | .normal (.object i) => .done i
    | _ => .blocked "constructor did not return an object"

theorem instance_eq (c : ObjectId) (h : Memory) :
    effect (instanceAt c) h = IteratorAdapt.instantiate h c true := by
  rw [instanceAt,sequence,construct_eq,IteratorAdapt.instantiate]
  dsimp only [Bool.true_eq,ite_true]
  apply continue_eq
  rintro ⟨exit,t⟩
  cases exit with
  | normal v => cases v <;> rfl
  | _ => rfl

theorem instance_iff :
    Ends (instanceAt c) h i t ↔ IteratorShape.construct h (some c) = some (.normal (.object i),t) := by
  rw [instanceAt,AsyncMachine.bind]
  constructor
  · rintro ⟨exit,u,run,check⟩
    cases exit with
    | normal v =>
      cases v with
      | object =>
        obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp (relation.mp check)
        exact (construct_eq _ _).symm.trans (Flow.Linear.trace_iff.mp run)
      | _ => cases relation.mp check
    | _ => cases relation.mp check
  · intro hit
    exact ⟨.normal (.object i),t,Flow.Linear.trace_iff.mpr ((construct_eq _ _).trans hit),
      relation.mpr .done⟩

theorem fresh_iff :
    Ends (instanceAt c) h i t ↔ c ≠ IteratorPlan.iterCtor ∧ ∃ p,
      IteratorShape.readPrototype h c = some p ∧ h.allocate {prototype := some p} = (i,t) := by
  rw [instance_iff,IteratorShape.construct]
  split
  next eq =>
    constructor
    · intro hit; cases hit
    · exact fun hit => False.elim (hit.1 eq)
  next ne =>
    constructor
    · intro hit
      obtain ⟨p,slot,out⟩ := Assign.bind_some_iff.mp hit
      cases out
      exact ⟨ne,p,slot,rfl⟩
    · rintro ⟨_,p,slot,made⟩
      rw [slot]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [made]
      rfl

def create (c : ObjectId) (f : Option Field) : Code Memory ObjectId :=
  (instanceAt c).bind fun i => (initField i f).bind fun _ => .done i

theorem create_eq (c : ObjectId) (f : Option Field) (h : Memory) :
    effect (create c f) h = IteratorLazy.create h c f := by
  rw [create,sequence,instance_eq,IteratorLazy.create]
  apply continue_eq
  rintro ⟨id,t⟩
  dsimp only
  rw [← initialize_eq,sequence,store]
  cases effect (initField id f) t with
  | none => rfl
  | some pair => obtain ⟨⟨⟩,_⟩ := pair; rfl

theorem create_iff :
    Ends (create c f) h i t ↔
      ∃ u, Ends (instanceAt c) h i u ∧ Ends (initField i f) u () t := by
  rw [create,AsyncMachine.bind]
  constructor
  · rintro ⟨j,u,made,last⟩
    obtain ⟨⟨⟩,z,wrote,done⟩ := AsyncMachine.bind.mp last
    obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp (relation.mp done)
    exact ⟨u,made,wrote⟩
  · rintro ⟨u,made,wrote⟩
    exact ⟨i,u,made,AsyncMachine.bind.mpr ⟨(),t,wrote,relation.mpr .done⟩⟩

end JsProof.JSCert.Registered.IteratorClassFields
