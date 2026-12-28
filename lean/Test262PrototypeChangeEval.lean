import Test262PrototypeChangeTerms

/-! Left-to-right operand evaluation. Failed arguments and absent
methods never count as evidence that an operation threw TypeError. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeChange
open Objects
open DescriptorScripts (Store State V root)
open Prototypes.Change (API)
abbrev Reply := Outcome State V

def legacyCall (h : Store) (name : String) (receiver proposal : Atom) : Option Reply := do
  let .object f ← DescriptorScripts.lookup h name | none
  let fn ← h.node f
  guard (decide (fn.prototype = some functionProto))
  let (x,t) ← atom h receiver
  let (y,u) ← atom t proposal
  if f == getter then readProto u x
  else if f == setter then Prototypes.Change.run root .legacy u x y
  else none

-- Only user-created properties can be observed by ordinary member
-- syntax. An absent entry in the intrinsic projection is inconclusive.
def represented (h : Store) (i : ObjectId) (k : Key) :=
  match search h i k h.nodes.length with
  | some (some found) => decide (functionProto < found.owner)
  | _ => false

def eval (h : Store) : Action → Option Reply
  | .read term => do
    let (v,t) ← atom h term
    return (.normal v,t)
  | .invoke api left right => do
    let (x,t) ← atom h left
    let (y,u) ← atom t right
    Prototypes.Change.run root api u x y
  | .prototype term => do
    let (v,t) ← atom h term
    readProto t v
  | .legacyCall f a b => legacyCall h f a b
  | .assign left right => do
    let (.object i,t) ← atom h left | none
    let (v,u) ← atom t right
    assignWith (Prototypes.Change.update root) u i i v
  | .member name k => do
    let .object i ← DescriptorScripts.lookup h name | none
    guard (represented h i (.string k))
    get invoke h i (.string k) (.object i) h.nodes.length
  | .typeofRef name => do
    let kind ← intrinsicName (← DescriptorScripts.lookup h name)
    return (.normal (.primitive (.text kind)),h)
  | .prevent term => do
    let (.object i,t) ← atom h term | none
    let (.normal true,u) ← Objects.Integrity.ordinary.prevent t i | none
    return (.normal (.object i),u)

theorem invoked (ok : eval h (.invoke api a b) = some result) :
    ∃ x t y u, atom h a = some (x,t) ∧ atom t b = some (y,u) ∧
      Prototypes.Change.Applied root api u x y result := by
  rw [eval] at ok
  obtain ⟨⟨x,t⟩,left,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨y,u⟩,right,ok⟩ := Assign.bind_some_iff.mp ok
  exact ⟨x,t,y,u,left,right,Prototypes.Change.applied ok⟩

theorem legacy_assignment (ok : eval h (.assign a b) = some result) :
    ∃ i t v u, atom h a = some (.object i,t) ∧ atom t b = some (v,u) ∧
      Search u i Prototypes.legacyKey u.nodes.length (some ⟨root,legacy⟩) ∧
      ∃ raw, Set invoke u i Prototypes.legacyKey v (.object i) u.nodes.length raw ∧
        result = strictResult v raw ∧ raw.1 ≠ .normal false := by
  rw [eval] at ok
  obtain ⟨⟨x,t⟩,left,ok⟩ := Assign.bind_some_iff.mp ok
  cases x with
  | primitive | symbol => cases ok
  | object i =>
    obtain ⟨⟨v,u⟩,right,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨search,raw,ran,same⟩ := assigned ok
    refine ⟨i,t,v,u,left,right,search,raw,ran,same,?_⟩
    intro no
    exact assignment_not_false ok raw.2 (by rw [set_iff.mp ran,← no])

theorem inherited_read (ok : eval h (.member name k) = some result) :
    ∃ i, DescriptorScripts.lookup h name = some (.object i) ∧
      Get invoke h i (.string k) (.object i) h.nodes.length result := by
  rw [eval] at ok
  obtain ⟨v,id,ok⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | primitive | symbol => cases ok
  | object i =>
    obtain ⟨_,ran⟩ := DescriptorScripts.guard_then.mp ok
    exact ⟨i,id,get_iff.mpr ran⟩

def normal (h : Store) (action : Action) : Option (V × Store) := do
  let (.normal value,t) ← eval h action | none
  guard (!t.extra.invalid)
  return (value,t)

theorem normal_iff : normal h action = some (v,t) ↔
    eval h action = some (.normal v,t) ∧ t.extra.invalid = false := by
  constructor
  · intro ok
    unfold normal at ok
    obtain ⟨⟨exit,u⟩,ran,more⟩ := Assign.bind_some_iff.mp ok
    cases exit with
    | typeError | throwValue => cases more
    | normal =>
      obtain ⟨good,done⟩ := DescriptorScripts.guard_then.mp more
      cases done
      exact ⟨ran,(Bool.not_eq_true' _).mp good⟩
  · rintro ⟨ran,good⟩
    unfold normal
    rw [ran]
    change (do guard (!t.extra.invalid); return (v,t) : Option (V × Store)) = _
    rw [good];rfl

end JsProof.Test262.PrototypeChange
