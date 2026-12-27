import Test262ClassFieldValueState

/-!
Captured arrows ignore a supplied call receiver. A private accessor
method uses its dynamic receiver and lexical owner instead. A block
arrow with a super write records the assignment effect and returns
undefined by ordinary completion of the block.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldValue
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain constant)
open JsProof.Test262.Runtime (Lexeme)
open FunctionMetadata (ascii)
open Objects.ClassDefinition (Defined)

def actions (c : Capture) (name : String) (d : Datum) :=
  SuperRef.assignment plain true c.home (constant (.object c.self)) (constant (str name))
    (constant (.primitive d))

def invoke (c : Capture) (s : State) (caller : ObjectId) : Option (V × State) :=
  match c.fn.body with
  | .result d => some (.primitive d,s)
  | .lexical => some (.object c.self,s)
  | .readPrivate => do
    let value ← s.slot ⟨caller,c.owner,"field"⟩
    return (value,s)
  | .assign name d => do
    let (.normal _,h) ← Assignment.run (actions c name d) s.heap | none
    return (.undef,{s with heap := h})

def Invoked (c : Capture) (s : State) (caller : ObjectId) (v : V) (t : State) : Prop :=
  match c.fn.body with
  | .result d => v = .primitive d ∧ t = s
  | .lexical => v = .object c.self ∧ t = s
  | .readPrivate => s.slot ⟨caller,c.owner,"field"⟩ = some v ∧ t = s
  | .assign name d =>
    ∃ out h, Assignment.Executes (actions c name d) s.heap (.normal out,h) ∧
      v = .undef ∧ t = {s with heap := h}

def call (s : State) (i : ObjectId) (name : String) : Option (V × State) := do
  let .object fn ← ObjectBox.read s.heap i (key name) | none
  let c ← s.closure fn
  invoke c s i

def Called (s : State) (i : ObjectId) (name : String) (v : V) (t : State) :=
  ∃ fn c, ObjectBox.read s.heap i (key name) = some (.object fn) ∧ s.closure fn = some c ∧
    Invoked c s i v t

variable {s t : State} {i : ObjectId} {v : V} {c : Capture} {name : String}
  {h : World} {k : Key} {d : Datum}

theorem ordinary (ok : ObjectBox.read h i k = some v) (call : Calls ObjectBox.State) :
    Get call h i k (.object i) h.nodes.length (.normal v,h) := by
  obtain ⟨hit,found,rest⟩ := unpack ok
  refine ⟨hit,search_iff.mpr found,?_⟩
  cases hit with
  | none => cases rest;exact .absent
  | some hit =>
    obtain ⟨_,descriptor⟩ := hit
    cases descriptor <;> cases rest
    exact .data

theorem invoke_iff : invoke c s i = some (v,t) ↔ Invoked c s i v t := by
  unfold invoke Invoked
  cases c.fn.body with
  | result | lexical =>
    constructor
    · intro ok;cases ok;exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;rfl
  | readPrivate =>
    constructor
    · intro ok
      obtain ⟨_,slot,done⟩ := unpack ok
      cases done
      exact ⟨slot,rfl⟩
    · rintro ⟨slot,rfl⟩
      exact repack slot rfl
  | assign name d =>
    constructor
    · intro ok
      obtain ⟨⟨out,_⟩,ran,last⟩ := unpack ok
      cases out <;> cases last
      exact ⟨_,_,Assignment.run_iff.mp ran,rfl,rfl⟩
    · rintro ⟨_,_,ran,rfl,rfl⟩
      exact repack (Assignment.run_iff.mpr ran) rfl

theorem call_iff : call s i name = some (v,t) ↔ Called s i name v t := by
  constructor
  · intro ok
    obtain ⟨fn,read,next⟩ := unpack ok
    cases fn with
    | object fn =>
      obtain ⟨_,closed,ran⟩ := unpack next
      exact ⟨fn,_,read,closed,invoke_iff.mp ran⟩
    | _ => cases next
  · rintro ⟨_,_,read,closed,ran⟩
    exact repack read (repack closed (invoke_iff.mpr ran))

theorem lexical (arrow : c.fn.body = .lexical) (s : State) (caller : ObjectId) :
    invoke c s caller = some (.object c.self,s) := by rw [invoke,arrow]

theorem captured_write (arrow : c.fn.body = .assign name d) (ok : Invoked c s i v t) :
    v = .undef ∧ ∃ base, s.heap.node c.home = some base ∧
      SuperRef.Put plain true s.heap
        ⟨Prototypes.encode base.prototype,str name,.object c.self⟩ (.primitive d)
        (.normal (),t.heap) := by
  rw [Invoked,arrow] at ok
  obtain ⟨_,_,ran,rfl,rfl⟩ := ok
  obtain ⟨⟨baseId,k,self⟩,mid,_,resolved,rhs,put⟩ := Assignment.normal_iff.mp ran
  change SuperRef.resolve c.home (constant (.object c.self)) (constant (str name)) s.heap =
    some (.normal ⟨baseId,k,self⟩,mid) at resolved
  obtain ⟨_,base,recv,index,node,parent⟩ := SuperRef.resolved.mp resolved
  cases recv
  cases index
  cases rhs
  cases parent
  exact ⟨rfl,base,node,SuperRef.put_iff.mp put⟩
end JsProof.Test262.ClassFieldValue
