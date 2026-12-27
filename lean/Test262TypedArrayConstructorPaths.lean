import Test262TypedArrayConstructorRead
import ObjectRules

/-! For a fresh concrete typed array the admitted keys use OrdinaryGet,
outside canonical numeric indices (§10.4.5.5). They miss the concrete
prototype's own constructor and BYTES_PER_ELEMENT before reaching the
method on %TypedArray%.prototype (§23.2.7). Symbol.iterator aliases values.
The ordinary heap retains exactly the projection needed by this read. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayConstructors
open Objects TypedArrays TypedArrayBrands

def KeyName.canonical : KeyName → String
  | .iterator => "values"
  | .word name => name

def KeyName.property : KeyName → Key
  | .iterator => .symbol 0
  | .word name => .string (Assignments.ascii name)

-- None of the exact strings of numeric indices, infinities and NaN
-- starts with a lower-case ASCII letter. Also exclude the concrete
-- prototype's two named properties.
def KeyName.permitted : KeyName → Bool
  | .iterator => true
  | .word name =>
    (bytes name).head?.any (fun c => 'a' ≤ c && c ≤ 'z') &&
      name != "constructor" && name != "BYTES_PER_ELEMENT"

def Member.site (target : Member) (binding : Option Seed) : Site :=
  if binding.isSome || target.prototype then .prototype else .constructor

def Member.accepts (target : Member) (binding : Option Seed) : Bool :=
  let root := match binding with
    | none => decide (target.root = "TypedArray")
    | some seed => decide (target.root = seed.name) && !target.prototype
  let location := match target.key with
    | .iterator => decide (target.site binding = .prototype)
    | .word _ => true
  root && location && target.key.permitted

def Member.find (target : Member) (binding : Option Seed) : Option Entry :=
  if target.accepts binding then resolve (target.site binding) target.key.canonical else none

variable {m : Member} {binding : Option Seed} {e : Entry}

theorem member_iff : m.find binding = some e ↔
    m.accepts binding = true ∧
    resolve (m.site binding) m.key.canonical = some e := by
  rw [Member.find]
  cases m.accepts binding with
  | false => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩
  | true => exact ⟨(fun eq => ⟨rfl,eq⟩),fun ok => ok.2⟩

theorem found_entry (found : m.find binding = some e) :
    e ∈ entries ∧ e.data = true ∧ e.method ∈ table := by
  have hit := (member_iff.mp found).2
  obtain ⟨mem,site,_⟩ := resolve_sound hit
  have data : e.data = true := by
    rw [Entry.data,site,Member.site]
    cases (binding.isSome || m.prototype) <;> rfl
  exact ⟨mem,data,table_member hit data⟩

theorem stored_method (found : m.find binding = some e) (h : Store) :
    h.node e.id = some (.method e) ∧ h.callable (.object e.id) = true ∧
    h.constructible (.object e.id) = false :=
  ⟨method_node _ (member_iff.mp found).2,method_flags _ (member_iff.mp found).2⟩

def viewId := cutoff + 1
def concreteId := cutoff + 2

def Seed.fresh (seed : Seed) : Store := ({} : Store).withArray seed.element seed.count

def Seed.record (seed : Seed) : Witness :=
  ⟨viewId,({} : Store).view seed.element seed.count,.live (seed.count * seed.element.bytes)⟩

theorem fresh_valid (seed : Seed) :
    validate seed.fresh.slots seed.fresh.load (.object viewId) = .normal seed.record :=
  array_valid {} seed.element seed.count

private def projectedInstance : Object := {prototype := some concreteId}
private def concretePrototype : Object := {prototype := some prototypeId}

def chain (key : Key) (e : Entry) : Heap Unit :=
  let holder := ({} : Object).put key (.data (.object e.id) true false true)
  ⟨[{},holder] ++ List.replicate (cutoff-1) ({} : Object) ++ [projectedInstance,concretePrototype],()⟩

theorem inherited (key : Key) (e : Entry) (call : Calls Unit) :
    Get call (chain key e) viewId key (.object viewId) 3
      (.normal (.object e.id),chain key e) := by
  have view : (chain key e).node viewId = some projectedInstance := rfl
  have parent : (chain key e).node concreteId = some concretePrototype := rfl
  have proto : (chain key e).node prototypeId =
      some (({} : Object).put key (.data (.object e.id) true false true)) := rfl
  exact ⟨_,.parent view rfl rfl (.parent parent rfl rfl (.own proto
    (Object.own_put _ _ _))),.data⟩

def Initial (m : Member) (e : Entry) : Option Seed → Prop
  | none => m.root = "TypedArray"
  | some seed =>
    m.root = seed.name ∧ m.prototype = false ∧ m.key.permitted = true ∧
    validate seed.fresh.slots seed.fresh.load (.object viewId) = .normal seed.record ∧
    ∀ call : Calls Unit,
      Get call (chain m.key.property e) viewId m.key.property (.object viewId) 3
        (.normal (.object e.id),chain m.key.property e)

theorem initialized (found : m.find binding = some e) : Initial m e binding := by
  have checked := (member_iff.mp found).1
  unfold Member.accepts at checked
  dsimp only at checked
  rw [Bool.and_eq_true,Bool.and_eq_true] at checked
  obtain ⟨⟨root,_⟩,key⟩ := checked
  cases binding with
  | none => exact (show m.root = "TypedArray" from of_decide_eq_true root)
  | some seed =>
    change (decide (m.root = seed.name) && !m.prototype) = true at root
    rw [Bool.and_eq_true] at root
    refine ⟨of_decide_eq_true root.1,?_,key,fresh_valid _,inherited _ _⟩
    cases proto : m.prototype with
    | false => rfl
    | true => rw [proto] at root;cases root.2

end JsProof.Test262.TypedArrayConstructors
