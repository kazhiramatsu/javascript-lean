import ObjectConstructorRealm
import ObjectResourceStack

/-! ECMA-262 draft §§27.3.1, 27.4.1. Calling without new is an
immediate TypeError. A custom newTarget may select an unrelated
prototype or produce an abrupt completion before allocation. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Resources
open ConstructorRealm (Ops Default protoKey)
variable {S : Type} {op : Ops (Slots S)} {fallback : Default}
  {k : Kind} {h t : State S} {i j : ObjectId}

def construct (op : Ops (Slots S)) (k : Kind) (fallback : Default)
    (target : Option ObjectId) (h : State S) : Option (Outcome (Slots S) ObjectId) :=
  match target with
  | none => some (.typeError,h)
  | some f =>
    Outcome.after (ConstructorRealm.read op f fallback h) fun p u =>
      let (id,v) := create k p u
      some (.normal id,v)

def Constructed (op : Ops (Slots S)) (k : Kind) (fallback : Default)
    (i : ObjectId) (h : State S) :=
  Outcome.Follows (ConstructorRealm.Read op i fallback h) fun p u out =>
    ∃ j v, create k p u = (j,v) ∧ u.node j = none ∧
      v.node j = some {prototype := some p} ∧ v.extra.stacks j = some (k,.pending []) ∧
      out = (.normal j,v)

theorem construct_iff :
    construct op k fallback (some i) h = some out ↔ Constructed op k fallback i h out := by
  apply Outcome.after_iff (fun _ => ConstructorRealm.read_iff)
  intro p u
  constructor
  · intro ok
    cases ok
    obtain ⟨free,node,slot,_⟩ := allocated u k p []
    exact ⟨_,_,rfl,free,node,slot,rfl⟩
  · rintro ⟨id,t,hit,_,_,_,rfl⟩
    rw [hit]

theorem no_target (op : Ops (Slots S)) (k : Kind) (fallback : Default) (h : State S) :
    construct op k fallback none h = some (.typeError,h) := rfl

theorem prototype (access : Get op.calls h i protoKey (.object i) op.fuel (.normal (.object j),t))
    (k : Kind) (fallback : Default) :
    construct op k fallback (some i) h =
      some (.normal (create k j t).1,(create k j t).2) := by
  rw [construct,ConstructorRealm.own_object (fallback := fallback) access]
  rfl

theorem defaulted (access : Get op.calls h i protoKey (.object i) op.fuel (.normal v,t))
    (other : ∀ j, v ≠ .object j) (slot : op.realm i = some realm)
    (k : Kind) (fallback : Default) :
    construct op k fallback (some i) h =
      some (.normal (create k (fallback realm) t).1,(create k (fallback realm) t).2) := by
  rw [construct,ConstructorRealm.realm_default (fallback := fallback) access other slot]
  rfl

theorem interrupted (access : Get op.calls h i protoKey (.object i) op.fuel (.throwValue e,t))
    (k : Kind) (fallback : Default) :
    construct op k fallback (some i) h = some (.throwValue e,t) := by
  exact construct_iff.mpr (.thrown (.thrown access))

end JsProof.Objects.Resources
