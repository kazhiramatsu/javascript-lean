import Test262KeyedTableConstruct

/-!
Lookup runs on the base expression before either the receiver override
or the arguments. The getter for size receives the original receiver.
For an explicit call, the method and Function.prototype.call are both
read from the ordinary heap. Internal slots are checked on this alone.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedTable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Keyed (Method)

def owner (s : State) (id : ObjectId) : Option Brand :=
  match s.table id with
  | some t => some t.kind
  | none => brands.find? fun b => decide (id = proto b)

def getter (b : Brand) : Found :=
  ⟨proto b,.accessor (some (fn b .size)) none false true⟩

def locate (s : State) (id : ObjectId) (b : Brand) (m : Method) : Option Unit := do
  if m = .size then
    let hit ← Objects.search s.heap id (key "size") s.heap.nodes.length
    guard (decide (hit = some (getter b)))
  else verifyRead s.heap id (key m.label) (.object (fn b m))

def Located (s : State) (id : ObjectId) (b : Brand) (m : Method) : Prop :=
  if m = .size then Search s.heap id (key "size") s.heap.nodes.length (some (getter b))
  else ClassBoxed.Data s.heap id (key m.label) (.object (fn b m))

def receiver (s : State) (id : ObjectId) (b : Brand) (m : Method) :
    Option String → Option ObjectId
  | none => some id
  | some x => do
    guard (decide (m ≠ .size))
    verifyRead s.heap (fn b m) (key "call") (.object callId)
    bound s x

def This (s : State) (id : ObjectId) (b : Brand) (m : Method) (i : ObjectId) :
    Option String → Prop
  | none => id = i
  | some x => m ≠ .size ∧ ClassBoxed.Data s.heap (fn b m) (key "call") (.object callId) ∧
      ObjectBox.lookup s.heap x = some (.object i)

structure Target where
  kind : Brand
  id : ObjectId

def select (s : State) (id : ObjectId) (c : Call) : Option Target := do
  let b ← owner s id
  guard (Method.supported b c.method)
  locate s id b c.method
  let i ← receiver s id b c.method c.explicitThis
  return ⟨b,i⟩

def Selected (s : State) (id : ObjectId) (c : Call) (target : Target) :=
  owner s id = some target.kind ∧ Method.supported target.kind c.method = true ∧
    Located s id target.kind c.method ∧
    This s id target.kind c.method target.id c.explicitThis

variable {s : State} {b : Brand} {id i : ObjectId} {m : Method} {x : Option String}
  {target : Target} {c : Call}

theorem locate_iff : locate s id b m = some () ↔ Located s id b m := by
  unfold locate Located
  split
  · constructor
    · intro ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases of_decide_eq_true (guarded ok)
      exact search_iff.mpr hit
    · intro ok
      exact repack (search_iff.mp ok) (by rw [decide_eq_true rfl];rfl)
  · exact verify_iff

theorem Located.getter_call (ok : Located s id b .size) (call : Calls ObjectBox.State) :
    Get call s.heap id (key "size") (.object id) s.heap.nodes.length
      (call (fn b .size) (.object id) [] s.heap) := by
  exact ⟨some (getter b),ok,.getter⟩

theorem receiver_iff : receiver s id b m x = some i ↔ This s id b m i x := by
  cases x with
  | none => exact Option.some.injEq _ _ |>.to_iff
  | some x =>
    constructor
    · intro ok
      obtain ⟨_,method,ok⟩ := unpack ok
      obtain ⟨_,read,ok⟩ := unpack ok
      exact ⟨of_decide_eq_true (guarded method),verify_iff.mp read,bound_iff.mp ok⟩
    · rintro ⟨method,read,ok⟩
      exact repack (x := ()) (by rw [decide_eq_true method];rfl)
        (repack (verify_iff.mpr read) (bound_iff.mpr ok))

theorem select_iff : select s id c = some target ↔ Selected s id c target := by
  constructor
  · intro ok
    obtain ⟨_,which,ok⟩ := unpack ok
    obtain ⟨_,supported,ok⟩ := unpack ok
    obtain ⟨_,found,ok⟩ := unpack ok
    obtain ⟨_,self,done⟩ := unpack ok
    cases done
    exact ⟨which,guarded supported,locate_iff.mp found,receiver_iff.mp self⟩
  · rintro ⟨which,supported,found,self⟩
    exact repack which (repack (x := ()) (by rw [supported];rfl)
      (repack (locate_iff.mpr found) (repack (receiver_iff.mpr self) rfl)))
end JsProof.Test262.KeyedTable
