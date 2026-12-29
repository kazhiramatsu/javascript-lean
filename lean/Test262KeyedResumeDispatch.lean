import Test262KeyedResumeRead
import Test262KeyedResumeLaws

/-!
Resolve the selected method and (for a borrowed call) its call
property before evaluating the explicit receiver. A fresh argument
iterator has its own state, even if both iterators view the same table.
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

def explicit : Receiver → Bool
  | .implicitThis => false
  | _ => true

def argument (s : State) (x : String) (i : ObjectId) : Receiver → Option (V × State)
  | .implicitThis | .same => some (.object i,s)
  | .value a => do
    let (v,t) ← KeyedTable.value s.data a
    return (v,KeyedIterator.replace s t)
  | .other form => do
    let id ← bound s.data x
    let (j,t) ← spawn s id form
    return (.object j,t)

def Argument (s : State) (x : String) (i : ObjectId) (v : V) (t : State) : Receiver → Prop
  | .implicitThis | .same => v = .object i ∧ t = s
  | .value a => ∃ data, KeyedTable.value s.data a = some (v,data) ∧ t = KeyedIterator.replace s data
  | .other form => ∃ id j, ObjectBox.lookup s.data.heap x = some (.object id) ∧
      Spawned s id form j t ∧ v = .object j

def resolve (s : State) (i : ObjectId) (b : Brand) (r : Receiver) : Option Unit := do
  verifyRead s.data.heap i (key "next") (.object (nextId b))
  if explicit r then verifyRead s.data.heap (nextId b) (key "call") (.object KeyedTable.callId)
  else pure ()

def Resolved (s : State) (i : ObjectId) (b : Brand) (r : Receiver) :=
  ClassBoxed.Data s.data.heap i (key "next") (.object (nextId b)) ∧
    (explicit r = true →
      ClassBoxed.Data s.data.heap (nextId b) (key "call") (.object KeyedTable.callId))

def dispatch (s : State) (x : String) (r : Receiver) : Option Answer := do
  let i ← bound s.data "iterator"
  let source ← s.find i
  resolve s i source.kind r
  let (v,t) ← argument s x i r
  invoke t source.kind v

def Dispatched (s : State) (x : String) (r : Receiver) (out : Answer) :=
  ∃ i it v t, ObjectBox.lookup s.data.heap "iterator" = some (.object i) ∧
    s.find i = some it ∧ Resolved s i it.kind r ∧ Argument s x i v t r ∧ Called t it.kind v out

variable {s t : State} {x : String} {r : Receiver} {i : ObjectId} {b : Brand}
  {v : V} {out : Answer}

theorem argument_iff : argument s x i r = some (v,t) ↔ Argument s x i v t r := by
  cases r with
  | implicitThis | same =>
    constructor
    · intro hit;cases hit;exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;rfl
  | value a =>
    constructor
    · intro hit
      obtain ⟨⟨_,_⟩,eval,done⟩ := unpack hit
      cases done
      exact ⟨_,eval,rfl⟩
    · rintro ⟨_,eval,rfl⟩;exact repack eval rfl
  | other form =>
    constructor
    · intro hit
      obtain ⟨_,id,rest⟩ := unpack hit
      obtain ⟨⟨_,_⟩,made,done⟩ := unpack rest
      cases done
      exact ⟨_,_,bound_iff.mp id,spawn_iff.mp made,rfl⟩
    · rintro ⟨_,_,id,made,rfl⟩
      exact repack (bound_iff.mpr id) (repack (spawn_iff.mpr made) rfl)

theorem resolve_iff : resolve s i b r = some () ↔ Resolved s i b r := by
  constructor
  · intro ok
    obtain ⟨_,look,rest⟩ := unpack ok
    refine ⟨verify_iff.mp look,?_⟩
    intro yes
    rw [ite_eq_left yes] at rest
    exact verify_iff.mp rest
  · rintro ⟨look,loan⟩
    refine repack (verify_iff.mpr look) ?_
    split
    next yes => exact verify_iff.mpr (loan yes)
    next => rfl

theorem dispatch_iff : dispatch s x r = some out ↔ Dispatched s x r out := by
  constructor
  · intro ok
    obtain ⟨_,id,rest⟩ := unpack ok
    obtain ⟨_,src,rest⟩ := unpack rest
    obtain ⟨_,lookup,rest⟩ := unpack rest
    obtain ⟨⟨_,_⟩,args,ran⟩ := unpack rest
    exact ⟨_,_,_,_,bound_iff.mp id,src,resolve_iff.mp lookup,
      argument_iff.mp args,invoke_iff.mp ran⟩
  · rintro ⟨_,_,_,_,id,src,lookup,args,ran⟩
    exact repack (bound_iff.mpr id) (repack src (repack (resolve_iff.mpr lookup)
      (repack (argument_iff.mpr args) (invoke_iff.mpr ran))))

theorem wrong_receiver (bad : Dispatched s x r (.typeError,t)) :
    ∃ i it v, ObjectBox.lookup s.data.heap "iterator" = some (.object i) ∧
      s.find i = some it ∧ Resolved s i it.kind r ∧ Argument s x i v t r ∧
      ¬ ∃ j that, v = .object j ∧ t.find j = some that ∧ that.kind = it.kind := by
  obtain ⟨_,_,_,_,whereAt,src,lookup,args,ran⟩ := bad
  obtain ⟨no,rfl⟩ := rejected.mp ran
  exact ⟨_,_,_,whereAt,src,lookup,args,no⟩

end JsProof.Test262.KeyedResume
