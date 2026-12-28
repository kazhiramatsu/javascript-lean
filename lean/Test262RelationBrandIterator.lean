import Test262RelationBrandClass

/-!
The first next evaluates the return expression up to its bare yield. The second next receives the new object as the yield result. Re-entry and abrupt requests are outside the grammar. Each transition between suspension points is atomic. A later normal request on the completed handle cannot repeat the membership operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationBrand
open Values (Text Datum Number)
open Objects
open Classes (Address Slot Store)
open Classes.PrivateScope (Scope Binding Resolves resolve)

inductive Phase where
  | suspendedStart | suspendedYield | completed
  deriving DecidableEq, Repr

structure Iter where
  id : ObjectId
  phase : Phase
  deriving Repr

def truth (v : Bool) : Objects.Value := .primitive (.flag v)

def result (value : Objects.Value) (done : Bool) : Object :=
  {properties :=
    [(.string [118,97,108,117,101],.fresh value),(.string [100,111,110,101],.fresh (truth done))]}

def readValue (h : Store) (id : ObjectId) : Option Bool := do
  let o ← h.node id
  let some (.data (.primitive (.flag b)) ..) := o.own (.string [118,97,108,117,101]) | none
  pure b

theorem extract (h : Store) (b done : Bool) :
    readValue (h.allocate (result (truth b) done)).2 h.nodes.length = some b := by
  have hit : (h.allocate (result (truth b) done)).2.node h.nodes.length =
      some (result (truth b) done) := h.node_allocate _
  rw [readValue,hit]; rfl

def start (h : Store) : Iter × Store :=
  let (i,t) := h.allocate {}
  (⟨i,.suspendedStart⟩,t)

def pause (h : Store) (it : Iter) : Option (Iter × Store) :=
  match it.phase with
  | .suspendedStart =>
    let (_,t) := h.allocate (result .undef false)
    some (⟨it.id,.suspendedYield⟩,t)
  | _ => none

def resume (h : Store) (it : Iter) (gate : Gate) (arg : ObjectId) :
    Option (Iter × Objects.Value × ObjectId × Store) :=
  match it.phase with
  | .suspendedStart => none
  | .suspendedYield => do
    let b ← membership h arg gate
    let (i,t) := h.allocate (result (truth b) true)
    pure (⟨it.id,.completed⟩,truth b,i,t)
  | .completed =>
    let (i,t) := h.allocate (result .undef true)
    some (it,.undef,i,t)

theorem paused (h : Store) :
    pause (start h).2 (start h).1 =
      some (⟨h.nodes.length,.suspendedYield⟩,((h.allocate {}).2.allocate (result .undef false)).2) := rfl

theorem resumed {h id gate arg b}
    (ok : Checked h arg gate b) :
    resume h ⟨id,.suspendedYield⟩ gate arg =
      some (⟨id,.completed⟩,truth b,h.nodes.length,(h.allocate (result (truth b) true)).2) := by
  rw [resume,membership_iff.mpr ok]; rfl

theorem completed (h : Store) (id : ObjectId) (gate : Gate) (arg : ObjectId) :
    resume h ⟨id,.completed⟩ gate arg =
      some (⟨id,.completed⟩,.undef,h.nodes.length,(h.allocate (result .undef true)).2) := rfl

def iterate (h : Store) (gate : Gate) (source : Source) : Option (Bool × Store) := do
  let (it,t) := start h
  let (saved,u) ← pause t it
  let (receiver,s) ← make u source
  let (_,_,id,last) ← resume s saved gate receiver
  let b ← readValue last id
  pure (b,last)

def Iterated (h : Store) (gate : Gate) (source : Source) (answer : Bool) (last : Store) :=
  ∃ u receiver s,
    pause (start h).2 (start h).1 = some (⟨h.nodes.length,.suspendedYield⟩,u) ∧
    Made u source receiver s ∧ Checked s receiver gate answer ∧
    resume s ⟨h.nodes.length,.suspendedYield⟩ gate receiver =
      some (⟨h.nodes.length,.completed⟩,truth answer,s.nodes.length,last) ∧
    readValue last s.nodes.length = some answer

theorem iterate_iff {h gate source b last} :
    iterate h gate source = some (b,last) ↔ Iterated h gate source b last := by
  constructor
  · intro ok
    obtain ⟨⟨id,s⟩,arg,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨result,hit,rest⟩ := Assign.bind_some_iff.mp rest
    cases checked : membership s id gate with
    | none => rw [resume,checked] at hit; cases hit
    | some answer =>
      rw [resumed (membership_iff.mp checked)] at hit
      cases hit
      obtain ⟨actual,read,eq⟩ := Assign.bind_some_iff.mp rest
      rw [extract] at read
      cases read
      cases eq
      exact ⟨_,_,_,paused h,make_iff.mp arg,membership_iff.mp checked,
        resumed (membership_iff.mp checked),extract ..⟩
  · rintro ⟨u,id,s,pauseStep,arg,checked,done,got⟩
    have eq := Option.some.inj (pauseStep.symm.trans (paused h))
    cases eq
    exact Assign.bind_some_iff.mpr ⟨_,make_iff.mpr arg,
      Assign.bind_some_iff.mpr ⟨_,done,Assign.bind_some_iff.mpr ⟨_,got,rfl⟩⟩⟩

end JsProof.Test262.RelationBrand
