import ObjectRegExpLegacyAccessGet
import ObjectClassHeritage

/-! Relevant descriptors of %RegExp% and the two prototype chains.
The second constructor and its prototypes have fresh identities.
Its own accessors are never searched. Its role is the receiver only. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLegacyRealm
open Objects
open Values (Text Number)
open Objects.RegExpLegacyAccess

def prototype : Key := .string [112,114,111,116,111,116,121,112,101]
def ctorKey : Key := .string [99,111,110,115,116,114,117,99,116,111,114]
def owner : Object :=
  (constructor (some 1)).put prototype (.data (.object 3) false false false)

def bare (p : Nat) : Object := { prototype := some p }
def fresh : World Unit :=
  ⟨[owner,bare 2,{},bare 2,
    (bare 5).put prototype (.data (.object 7) false false false),bare 6,{},bare 6,
    bare 2,bare 3,bare 2] ++ List.replicate 5 ({} : Object) ++ List.replicate 21 (bare 1),
   initial ()⟩

theorem own (n : Name) : owner.own n.key = some n.descriptor := by
  have ne : n.key ≠ prototype := by
    cases n with
    | field f short => cases f <;> cases short <;> decide
    | capture d => cases d <;> decide
  rw [owner,Object.own_put_other _ ne,owns]

theorem local_key (n : Name) : Exposes fresh 0 0 n 1 := by
  have h : fresh.node 0 = some owner := rfl
  rw [Exposes,search,h]
  dsimp only
  rw [own]

def heritage (cast : Convert Unit) : ClassDefinition.Heritage (State Unit) :=
  ⟨1, fun i => decide (i = 0), fun h i => get (call 0 cast) h i prototype (.object i) 1⟩

theorem selected (cast : Convert Unit) :
    ClassDefinition.Selected (heritage cast) fresh (.object 0) (.normal ⟨0,some 3⟩,fresh) :=
  ClassDefinition.select_iff.mp rfl

def childId := fresh.nodes.length
def child : Object :=
  (bare 0).put prototype (.data (.object (childId+1)) false false false)
def members : Object := (bare 3).put ctorKey (.data (.object childId) true false true)
def extended : World Unit := ((fresh.allocate child).2.allocate members).2

theorem derived_fresh : fresh.node childId = none ∧ extended.node childId = some child ∧
    extended.node (childId+1) = some members ∧ child.prototype = some 0 ∧
    members.prototype = some 3 ∧ childId ≠ 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩

theorem inherited_key (n : Name) : Exposes extended 0 childId n 2 := by
  have miss : child.own n.key = none := by
    cases n with
    | field f short => cases f <;> cases short <;> rfl
    | capture d => cases d <;> rfl
  have searchHome : Exposes extended 0 0 n 1 := local_key n
  exact inherited (o := child) rfl rfl miss searchHome

theorem distinct_realms : fresh.node 4 = some
    ((bare 5).put prototype (.data (.object 7) false false false)) ∧
    fresh.node 0 = some owner ∧ (4 : ObjectId) ≠ 0 :=
  ⟨rfl,rfl,by decide⟩

end JsProof.Test262.RegExpLegacyRealm
