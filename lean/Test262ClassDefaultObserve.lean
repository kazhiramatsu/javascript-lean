import Test262ClassDefaultRealm

/-!
Evaluate both operands of each assertion. The ordinary data reads
must find own descriptors, except when explicitly walking a prototype
chain. A call without new fails only after all arguments are obtained.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDefault
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open JsProof.Test262.Runtime (Lexeme)

def objectId (h : World) (name : String) : Option ObjectId := do
  let .object id ← ObjectBox.lookup h name | none
  return id

def prototype (h : World) (owner : String) : Option ObjectId := do
  let id ← objectId h owner
  let .object proto ← ObjectBox.own h id (key "prototype") | none
  return proto

def Term.eval (m : Machine) : Term → Option V
  | .value v => some v
  | .binding x => ObjectBox.lookup m.heap x
  | .property x k => do ObjectBox.own m.heap (← objectId m.heap x) k
  | .constructor x => do ObjectBox.own m.heap (← prototype m.heap x) (key "constructor")
  | .typeof name => do
    let cls ← m.lookup name
    guard cls.layout.isSome
    return str "function"
  | .prototypeOf name select => do
    let id ← if select then prototype m.heap name else objectId m.heap name
    ClassDefault.prototypeOf m.heap (.object id)
  | .comparePrototype name owner => do
    let obj ← objectId m.heap name
    let proto ← prototype m.heap owner
    let parent ← ClassDefault.prototypeOf m.heap (.object obj)
    return flag (decide (parent = .object proto))
  | .member x owner => do
    let cls ← m.lookup owner
    let layout ← cls.layout
    let id ← objectId m.heap x
    let yes ← ObjectBox.chain m.heap layout.prototype m.heap.nodes.length id
    return flag yes

def observe (m : Machine) (lhs rhs : Term) : Option Machine := do
  let left ← lhs.eval m
  let right ← rhs.eval m
  guard (decide (left = right))
  return m

def Observed (m : Machine) (lhs rhs : Term) (t : Machine) :=
  m = t ∧ ∃ value, lhs.eval m = some value ∧ rhs.eval m = some value

theorem observed_iff {m t : Machine} {lhs rhs : Term} :
    observe m lhs rhs = some t ↔ Observed m lhs rhs t := by
  constructor
  · intro ok
    unfold observe at ok
    obtain ⟨a,left,ok⟩ := unpack ok
    obtain ⟨b,right,ok⟩ := unpack ok
    obtain ⟨_,same,done⟩ := unpack ok
    cases of_decide_eq_true (guarded same)
    cases done
    exact ⟨rfl,_,left,right⟩
  · rintro ⟨rfl,v,left,right⟩
    refine repack left (repack right ?_)
    rw [decide_eq_true (Eq.refl v)];rfl

def slots (h : World) (arr : ObjectId) (next : Nat) : Nat → Option (List V)
  | 0 => some []
  | fuel+1 => do
    let v ← ObjectBox.read h arr (Assign.indexKey next)
    return v :: (← slots h arr (next+1) fuel)

inductive Loaded (h : World) (arr : ObjectId) : Nat → Nat → List V → Prop where
  | empty : Loaded h arr start 0 []
  | add : ObjectBox.read h arr (Assign.indexKey start) = some v →
    Loaded h arr (start+1) n vs → Loaded h arr start (n+1) (v::vs)

theorem loaded_iff {h : World} {arr start n : Nat} {args : List V} :
    slots h arr start n = some args ↔ Loaded h arr start n args := by
  induction n generalizing start args with
  | zero =>
    constructor
    · intro ok;cases ok;exact .empty
    · intro ok;cases ok;rfl
  | succ n ih =>
    constructor
    · intro ok
      rw [slots] at ok
      obtain ⟨v,get,ok⟩ := unpack ok
      obtain ⟨vs,read,done⟩ := unpack ok
      cases done
      exact .add get (ih.mp read)
    · intro ok
      cases ok with
      | add get rest =>
        rw [slots]
        exact repack get (repack (ih.mpr rest) rfl)

def applyArgs (m : Machine) (cls : Class) : Option (List V) := do
  guard (decide (ObjectBox.read m.heap cls.id (key "apply") = some (.object applyId)))
  let _ ← objectId m.heap "obj"
  let array ← objectId m.heap "arr"
  let .primitive (.number len) ← ObjectBox.read m.heap array Assign.lengthKey | none
  let n ← Arrays.asLength len
  guard (n ≤ 128)
  slots m.heap array 0 n

def callArgs (m : Machine) (cls : Class) : Option (List V) → Option (List V)
  | none => applyArgs m cls
  | some values => some values

def withoutNew (m : Machine) : Class → Option (Outcome State V)
  | .base .. | .derived .. => some (.typeError,m.heap)
  | .bound .. => none

def callError (m : Machine) (name : String) (args : Option (List V)) : Option Machine := do
  let cls ← m.lookup name
  let _ ← callArgs m cls args
  let (.typeError,t) ← withoutNew m cls | none
  return {m with heap := t}

def Rejected (m : Machine) (name : String) (args : Option (List V)) (t : Machine) :=
  ∃ cls actual, m.lookup name = some cls ∧ callArgs m cls args = some actual ∧
    withoutNew m cls = some (.typeError,m.heap) ∧ t = m

theorem rejected_iff {m t : Machine} {name : String} {args : Option (List V)} :
    callError m name args = some t ↔ Rejected m name args t := by
  constructor
  · intro ok
    unfold callError at ok
    obtain ⟨cls,found,ok⟩ := unpack ok
    obtain ⟨vs,loaded,ok⟩ := unpack ok
    obtain ⟨⟨status,h⟩,called,done⟩ := unpack ok
    cases cls <;> cases called <;> cases done <;> exact ⟨_,vs,found,loaded,rfl,rfl⟩
  · rintro ⟨cls,vs,found,loaded,called,rfl⟩
    exact repack found (repack loaded (repack called rfl))
end JsProof.Test262.ClassDefault
