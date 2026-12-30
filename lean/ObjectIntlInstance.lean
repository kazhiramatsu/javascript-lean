import ObjectIntlConstruction

/-!
ECMA-262 §§10.1.13–14 and ECMA-402 (2026) §§10–19.
Observational projection to ordinary object identity, prototype, extensibility
and brand. The supported default initializations have no user-level effects;
this operation never inspects or compares any locale-dependent payload.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl
open ConstructorRealm (Ops Default instanceObject)
variable {S : Type}

def instanceAt (ops : Ops S) (fallback : Default) (target : ObjectId)
    (h : Heap S) : Option (Outcome S ObjectId) :=
  Outcome.after (ConstructorRealm.read ops target fallback h) fun p t =>
    let (i,u) := t.allocate (instanceObject p)
    some (.normal i,u)

def construct (ops : Ops S) (fallback : Default) (s : Service) (r : Request)
    (target : ObjectId) (h : Heap S) : Option (Outcome S ObjectId) :=
  if r.allowed s then instanceAt ops fallback target h else none

structure Created (ops : Ops S) (fallback : Default) (s : Service) (r : Request)
    (target : ObjectId) (h : Heap S) (i : ObjectId) (t : Heap S) : Prop where
  admitted : r.allowed s = true
  origin : ∃ p u, ConstructorRealm.Read ops target fallback h (.normal p,u) ∧
    u.allocate (instanceObject p) = (i,t) ∧ u.node i = none ∧ t.node i = some (instanceObject p)
  branded : ∀ old, initialized (register old i s) s.name (.object i) = true

variable {ops : Ops S} {fallback : Default} {s : Service} {r : Request}
  {target i : ObjectId} {h t : Heap S}

theorem created (ok : construct ops fallback s r target h = some (.normal i,t)) :
    Created ops fallback s r target h i t := by
  cases admitted : r.allowed s with
  | false => rw [construct,admitted] at ok; cases ok
  | true =>
    rw [construct,admitted] at ok
    change instanceAt ops fallback target h = _ at ok
    refine ⟨admitted,?_,fun old => initialized_here old i s⟩
    unfold instanceAt at ok
    cases read : ConstructorRealm.read ops target fallback h with
    | none => rw [read] at ok; cases ok
    | some out =>
      rw [read] at ok
      obtain ⟨answer,u⟩ := out
      cases answer with
      | typeError | throwValue => cases ok
      | normal p =>
        cases ok
        exact ⟨p,u,ConstructorRealm.read_iff.mp read,rfl,u.allocate_fresh (instanceObject p),
          u.node_allocate (instanceObject p)⟩

theorem Created.openObject (proof : Created ops fallback s r target h i t) :
    ∃ o, t.node i = some o ∧ o.extensible = true := by
  obtain ⟨_,_,_,_,_,installed⟩ := proof.origin
  exact ⟨_,installed,rfl⟩

theorem Created.ownBrand (proof : Created ops fallback s r target h i t)
    (old : Slots) (args : List Value) :
    ¬ Rejects (register old i s) s.name (.object i) args t := by
  intro denied
  have bad := rejects_iff.mp denied
  rw [proof.branded] at bad
  cases bad

theorem chosen {p : ObjectId} {u : Heap S} (admitted : r.allowed s = true)
    (lookup : ConstructorRealm.read ops target fallback h = some (.normal p,u)) :
    construct ops fallback s r target h =
      some (.normal (u.allocate (instanceObject p)).1,(u.allocate (instanceObject p)).2) := by
  rw [construct,admitted,ite_eq_left rfl,instanceAt,lookup]; rfl

theorem foreign {v : Value} {realm : ConstructorRealm.Realm} {u : Heap S}
    (admitted : r.allowed s = true)
    (lookup : Get ops.calls h target ConstructorRealm.protoKey (.object target)
      ops.fuel (.normal v,u))
    (primitive : ∀ id, v ≠ .object id) (origin : ops.realm target = some realm) :
    construct ops fallback s r target h =
      some (.normal (u.allocate (instanceObject (fallback realm))).1,
        (u.allocate (instanceObject (fallback realm))).2) :=
  chosen admitted (ConstructorRealm.realm_default lookup primitive origin)

theorem abrupt {e : Value} (admitted : r.allowed s = true)
    (lookup : Get ops.calls h target ConstructorRealm.protoKey (.object target)
      ops.fuel (.throwValue e,t)) :
    construct ops fallback s r target h = some (.throwValue e,t) := by
  rw [construct,admitted,ite_eq_left rfl,instanceAt,ConstructorRealm.failed lookup]; rfl

end JsProof.Objects.Intl
