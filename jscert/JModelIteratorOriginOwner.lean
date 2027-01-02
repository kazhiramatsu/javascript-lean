import JModelIteratorOriginStart

/-!
Programs that bind Object.getPrototypeOf use the actual instance returned by construction. Validation of that first lookup preserves the full heap and leaves the projected RegExp slots unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorOrigin
open Objects Test262
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence fetch insist emit emit_effect machine)
open IteratorObjects (Source Started Prepared)
open StringScripts (World proto getter)
open StringScripts.StringFlow (V)
open Strings.Composition (text)
open Values (Text)
open PrimitiveHome (key)

open StringFlags (Realm)
open Flow.PrototypeGraph (objectGet object_effect)
open Flow.ObjectEffect (normal normal_iff)
variable {A : Type}

def parent (id : ObjectId) : Code World ObjectId :=
  normal (objectGet StringCreation.boxes (.object id)) fun
    | .object i => .done i
    | _ => .blocked "expected a prototype object"

theorem parent_iff {id result : ObjectId} {h t : World} :
    Ends (parent id) h result t ↔
      Lineage.objectGet StringCreation.boxes h (.object id) = some (.normal (.object result),t) := by
  rw [parent,relation,normal_iff]
  constructor
  · rintro ⟨v,u,read,done⟩
    cases v with
    | object =>
      cases done
      rw [Flow.Linear.runs_iff,object_effect] at read
      exact read
    | _ => cases done
  · intro got
    refine ⟨.object result,t,?_,Flow.Runs.done⟩
    rw [Flow.Linear.runs_iff,object_effect]
    exact got

def owner (x : Source) (k : ObjectId → Code World A) : Code Realm A :=
  client x fun i => (parent i).bind k

theorem owner_iff {x : Source} {k : ObjectId → Code World A} {a : A} {t : Realm} :
    Ends (owner x k) (initial x) a t ↔
      Started x ∧ Ends (k x.kind.owner) x.heap a t.heap ∧ t.scope = (ready x).scope := by
  rw [owner,client_iff,AsyncMachine.bind]
  constructor
  · rintro ⟨ok,⟨i,u,lookup',ran⟩,scope⟩
    obtain ⟨rfl,rfl⟩ := AsyncMachine.unique lookup' (parent_iff.mpr ok.parent)
    exact ⟨ok,ran,scope⟩
  · rintro ⟨ok,ran,scope⟩
    exact ⟨ok,⟨_,_,parent_iff.mpr ok.parent,ran⟩,scope⟩

def Completed (x : Source) (p : Code Realm Unit) := ∃ t, Ends p (initial x) () t

theorem owned_iff {x : Source} {k : ObjectId → Code World Unit} :
    Completed x (owner x k) ↔ Started x ∧ ∃ t, Ends (k x.kind.owner) x.heap () t := by
  constructor
  · rintro ⟨t,ran⟩
    obtain ⟨ok,hit,_⟩ := owner_iff.mp ran
    exact ⟨ok,t.heap,hit⟩
  · rintro ⟨ok,t,hit⟩
    exact ⟨⟨t,(ready x).scope⟩,owner_iff.mpr ⟨ok,hit,rfl⟩⟩

end JsProof.JSCert.Registered.IteratorOrigin
