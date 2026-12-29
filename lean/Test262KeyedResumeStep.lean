import Test262KeyedResumeDispatch

/-!
Construction populates the original collection table using the
ordinary add/set methods. Both var assignment and rebinding retain
all previously stored iterator cursors, even the hidden ones.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedResume
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedIterator (Iterator State View iterProto nextId method defaultView canonicalView)
open KeyedTable (Brand verifyRead verify_iff bound bound_iff)
open ObjectBox (World)
open Keyed (Cursor Scan)
open Generator (Phase Located Valid)

def assign (s : State) (x : String) (v : V) :=
  KeyedIterator.replace s (KeyedTable.assign s.data .mutableVar x v)

def prepare (p : Program) : Option State := do
  let (v,data) ← KeyedTable.construct initial.data (.direct p.kind) p.items
  return assign (KeyedIterator.replace initial data) p.name v

def Prepared (p : Program) (s : State) :=
  ∃ v data, KeyedTable.Constructed initial.data (.direct p.kind) p.items v data ∧
    s = assign (KeyedIterator.replace initial data) p.name v

def allowed (s : State) (declare : Bool) :=
  KeyedTable.writable s.data (if declare then .mutableVar else .update) "iterator"

def create (s : State) (x : String) (declare : Bool) (form : Option View) : Option State := do
  guard (allowed s declare)
  let owner ← bound s.data x
  let (i,t) ← spawn s owner form
  return assign t "iterator" (.object i)

def Created (s : State) (x : String) (declare : Bool) (form : Option View) (z : State) :=
  allowed s declare = true ∧ ∃ owner i t,
    ObjectBox.lookup s.data.heap x = some (.object owner) ∧ Spawned s owner form i t ∧
    z = assign t "iterator" (.object i)

def observe (s : State) (x : String) (r : Receiver) (e : Expect) : Option State := do
  let (answer,t) ← dispatch s x r
  match e,answer with
  | .discard,.normal _ | .typeError,.typeError => return t
  | .save,.normal v =>
    guard (KeyedTable.writable t.data .update "result")
    return assign t "result" v
  | _,_ => none

def Observed (s : State) (x : String) (r : Receiver) (z : State) : Expect → Prop
  | .discard => ∃ v, Dispatched s x r (.normal v,z)
  | .typeError => Dispatched s x r (.typeError,z)
  | .save => ∃ v t, Dispatched s x r (.normal v,t) ∧
      KeyedTable.writable t.data .update "result" = true ∧ z = assign t "result" v

def step (s : State) (x : String) : Action → Option State
  | .regular c => KeyedIterator.run s c
  | .create d f => create s x d f
  | .call r e => observe s x r e

def Step (s : State) (x : String) (z : State) : Action → Prop
  | .regular c => KeyedIterator.Step s z c
  | .create d f => Created s x d f z
  | .call r e => Observed s x r z e

variable {s z : State} {x : String} {d : Bool} {form : Option View} {p : Program}
  {r : Receiver} {e : Expect} {a : Action}

theorem prepared_iff : prepare p = some s ↔ Prepared p s := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,made,done⟩ := unpack ok
    cases done
    exact ⟨_,_,KeyedTable.construct_iff.mp made,rfl⟩
  · rintro ⟨_,_,made,rfl⟩
    exact repack (KeyedTable.construct_iff.mpr made) rfl

theorem created_iff : create s x d form = some z ↔ Created s x d form z := by
  constructor
  · intro ok
    obtain ⟨_,check,rest⟩ := unpack ok
    obtain ⟨_,owner,rest⟩ := unpack rest
    obtain ⟨⟨_,_⟩,made,done⟩ := unpack rest
    cases done
    exact ⟨guarded check,_,_,_,bound_iff.mp owner,spawn_iff.mp made,rfl⟩
  · rintro ⟨check,_,_,_,owner,made,rfl⟩
    exact repack (x:=()) (by rw [check];rfl)
      (repack (bound_iff.mpr owner) (repack (spawn_iff.mpr made) rfl))

theorem observed_iff : observe s x r e = some z ↔ Observed s x r z e := by
  constructor
  · intro ok
    obtain ⟨⟨out,t⟩,ran,rest⟩ := unpack ok
    have call := dispatch_iff.mp ran
    cases e <;> cases out <;> try cases rest
    · exact ⟨_,call⟩
    · exact call
    · obtain ⟨_,check,done⟩ := unpack rest
      cases done
      exact ⟨_,_,call,guarded check,rfl⟩
  · intro ok
    cases e with
    | discard =>
      obtain ⟨_,call⟩ := ok
      exact repack (dispatch_iff.mpr call) rfl
    | typeError => exact repack (dispatch_iff.mpr ok) rfl
    | save =>
      obtain ⟨_,_,call,check,rfl⟩ := ok
      exact repack (dispatch_iff.mpr call) (repack (x:=()) (by rw [check];rfl) rfl)

theorem step_iff : step s x a = some z ↔ Step s x z a := by
  cases a with
  | regular => exact KeyedIterator.step_iff
  | create => exact created_iff
  | call => exact observed_iff

end JsProof.Test262.KeyedResume
