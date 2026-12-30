import Test262IntlTargetReflect
import Test262SymbolIdentity

/-!
A real assignment is followed by the later prototype read on the argument-array heap. An object-valued replacement always wins. Every primitive replacement uses the ordinary target function's own realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Intl (Service Request)
open IntlConstruction (calls plain)
open ConstructorRealm (protoKey instanceObject)

def incoming (h : Store) : ProtoRealm.Input → V × Store
  | .object => (.object h.nodes.length,(h.allocate plain).2)
  | .symbol => (.symbol (Symbols.firstFree + h.nodes.length),h)
  | .literal v => (.primitive v.value,h)

def update (h : Store) (v : V) : Option Store := do
  let (.normal true,t) ← Objects.set calls h target protoKey v (.object target) 1 | none
  return t

theorem updated {h v t} (ok : update h v = some t) :
    Objects.Set calls h target protoKey v (.object target) 1 (.normal true,t) := by
  obtain ⟨⟨status,u⟩,effect,ok⟩ := unpack ok
  cases status with
  | typeError | throwValue => cases ok
  | normal b =>
    cases b with
    | false => cases ok
    | true => cases ok;exact Objects.set_iff.mpr effect

def destination (foreign : Bool) : V → ObjectId
  | .object i => i
  | _ => choose (home foreign)

def present (h : Store) (v : V) :=
  (h.node target).any fun o => decide (o.own protoKey = some (.data v true false false))

def Loaded (h : Store) (v : V) :=
  Get calls h target protoKey (.object target) 1 (.normal v,h)

theorem loaded {h v} (ok : present h v = true) : Loaded h v := by
  cases node : h.node target with
  | none => rw [present,node] at ok;cases ok
  | some o =>
    rw [present,node,Option.any_some] at ok
    exact ⟨_,.own node (of_decide_eq_true ok),.data⟩

theorem chosen {h : Store} {v : V} (foreign : Bool) (found : Loaded h v) :
    ConstructorRealm.read (operations foreign) target choose h =
      some (.normal (destination foreign v),h) := by
  cases v with
  | object i => exact ConstructorRealm.own_object found
  | primitive _ | symbol _ =>
    exact ConstructorRealm.realm_default (r:=home foreign) found (fun _ hz => by cases hz) rfl

theorem differs {v : V} (nonobject : ∀ i, v ≠ .object i) :
    destination true v ≠ destination false v := by
  cases v with
  | object i => exact False.elim (nonobject i rfl)
  | primitive | symbol => exact (by decide : otherProto ≠ IntlConstruction.proto)

theorem independent (i : ObjectId) :
    destination true (.object i) = i ∧ destination false (.object i) = i := ⟨rfl,rfl⟩

structure Product (foreign : Bool) (s : Service) (r : Request) (a : Arguments)
    (v : V) (i : ObjectId) (t : Store) : Prop where
  read : Loaded a.staged.2 v
  created : Intl.Created (operations foreign) choose s r target a.staged.2 i t
  reflected : Forwarded foreign s r a i t
  exactParent : t.node i = some (instanceObject (destination foreign v))
  observed : ∀ realm, Lineage.objectGet realm t (.object i) =
    some (.normal (.object (destination foreign v)),t)

theorem product {foreign s r} {a : Arguments} {v i t} (small : a.values.length ≤ Arrays.maxLength)
    (seen : present a.staged.2 v = true)
    (ok : Intl.construct (operations foreign) choose s r target a.staged.2 = some (.normal i,t)) :
    Product foreign s r a v i t := by
  have origin := Intl.created ok
  have found := loaded seen
  have made := Intl.chosen origin.admitted (chosen foreign found)
  have identity := Option.some.inj (ok.symm.trans made)
  cases identity
  have node := a.staged.2.node_allocate (instanceObject (destination foreign v))
  refine ⟨found,origin,forwarded small ok,node,?_⟩
  intro realm
  rw [Lineage.object_agrees]
  exact Lineage.direct_iff.mpr ⟨_,node,rfl⟩

end JsProof.Test262.IntlTarget
