import JModelIteratorDenseArray

/-!
Evaluate each expression in the state left by its predecessor. The resulting sequence is read back from a fresh literal with one final done request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorDense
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
open Iteration.Indexed (plain Collected collect)
open IteratorPlan (Apply)
open IteratorPass (layout)
open IteratorTrace (arrayProto)
open Flow.Linear (isolate isolate_trace)
variable {u : Memory} {xs ys : List V} {actions : List Apply}
open IteratorInputs (Atom)
variable {s z : IteratorApply.Env} {items : List Atom}

def value (x : Atom) : Code IteratorApply.Env V :=
  (IteratorApply.demand x).bind fun
    | .normal v => .done v
    | _ => .blocked "abrupt array element"

theorem value_iff {a : Atom} {v : V} :
    Ends (value a) s v z ↔ IteratorInputs.demand s a = some (.normal v,z) := by
  rw [value,AsyncMachine.bind]
  constructor
  · rintro ⟨exit,t,ran,last⟩
    cases exit with
    | normal item =>
      obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp (relation.mp last)
      exact IteratorApply.demand_iff.mp ran
    | _ => cases relation.mp last
  · intro hit
    exact ⟨.normal v,z,IteratorApply.demand_iff.mpr hit,relation.mpr .done⟩

def entries := Flow.Events.compile value

theorem entries_iff :
    Ends (entries items) s xs z ↔ IteratorPass.list s items = some (xs,z) := by
  induction items generalizing s xs with
  | nil =>
    constructor
    · intro ran; cases relation.mp ran; rfl
    · intro hit; cases hit; exact relation.mpr .done
  | cons a rest ih =>
    constructor
    · intro ran
      obtain ⟨x,t,vs,one,more,rfl⟩ := Flow.Events.cons.mp (relation.mp ran)
      rw [IteratorPass.list,value_iff.mp (relation.mpr one)]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [ih.mp (relation.mpr more)]
      rfl
    · intro hit
      obtain ⟨⟨exit,t⟩,got,tail⟩ := Assign.bind_some_iff.mp hit
      cases exit with
      | normal x =>
        obtain ⟨⟨vs,u⟩,remaining,eq⟩ := Assign.bind_some_iff.mp tail
        cases eq
        exact relation.mpr (Flow.Events.cons.mpr ⟨x,t,vs,relation.mp (value_iff.mpr got),
          relation.mp (ih.mpr remaining),rfl⟩)
      | _ => cases tail

def enumerate (items : List Atom) : Code IteratorApply.Env (List V) :=
  (entries items).bind fun xs =>
    (IteratorApply.heap.embed (select xs)).bind fun _ => .done xs

theorem enumerate_iff :
    (∃ z, Ends (enumerate items) IteratorPass.empty xs z) ↔ IteratorPass.Enumerated items xs := by
  constructor
  · rintro ⟨z,ran⟩
    obtain ⟨ys,u,read,rest⟩ := AsyncMachine.bind.mp ran
    obtain ⟨_,_,array,done⟩ := AsyncMachine.bind.mp rest
    obtain ⟨rfl,_⟩ := Flow.Runs.done_iff.mp (relation.mp done)
    obtain ⟨h,selected,_⟩ := IteratorApply.embedded.mp array
    obtain ⟨o,i,t,lit,made,stepped⟩ := select_iff.mp selected
    exact ⟨ys,u,o,i,h,t,entries_iff.mp read,lit,made,stepped⟩
  · rintro ⟨ys,u,o,i,h,t,read,lit,made,stepped⟩
    have node : h.node i = some o := by
      have found := u.heap.node_allocate o
      rw [made] at found
      exact found
    obtain ⟨rfl,_⟩ := exact_values lit node (walk_iff.mpr stepped)
    exact ⟨{u with heap := h},AsyncMachine.bind.mpr ⟨_,_,entries_iff.mpr read,
      AsyncMachine.bind.mpr ⟨(),_,IteratorApply.embedded.mpr ⟨h,
        select_iff.mpr ⟨o,i,t,lit,made,stepped⟩,rfl⟩,relation.mpr .done⟩⟩⟩

end JsProof.JSCert.Registered.IteratorDense
