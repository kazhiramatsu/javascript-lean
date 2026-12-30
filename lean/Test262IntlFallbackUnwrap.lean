import Test262IntlFallbackProxy

/-!
An initialized target does not give the proxy a slot. Prove that
resolvedOptions continues on the hidden instance with the trap effects
preserved, for every admitted choice of result fields and locale.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFallback
open Values Objects


namespace Trap
open Intl.Legacy (Family)
open IntlLegacy (receiverId receiverValue createdId resolvedId poison)
open IntlConstruction (ctor proto callId access)
open GeneratorMeta (key Store)

def symbolType : Objects.Value → Option Values.Text
  | .symbol _ => some ((bytes "symbol").map Char.toNat)
  | _ => none

def allocateOptions (locale : Text) (fields : Intl.Options.Record.Results)
    (_ : ObjectId) (_ : List Objects.Value) (h : Store) : Option (Outcome Unit Objects.Value) :=
  let (i,t) := h.allocate (Intl.Options.Record.result locale fields)
  some (.normal (.object i),t)

abbrev Called (f : Family) (r : Realm) (enabled : Bool) {A : Type}
    (k : ObjectId → List Objects.Value → Store → Option (Outcome Unit A)) :=
  Intl.Legacy.method (ops r) enabled f (slots f true) proxy [] (start f r) k

structure Completed (f : Family) (r : Realm) : Prop where
  trace : Forwarded f r
  resolved : access (start f r) proto (key "resolvedOptions") (.object resolvedId)
  call : access (start f r) resolvedId (key "call") (.object callId)
  branded : Intl.Legacy.unwrap (ops r) true f (slots f true) receiverValue (start f r) =
    some (.normal receiverValue,start f r)
  unbranded : slots f true proxyId f.name = false
  unwrapped : Intl.Legacy.unwrap (ops r) true f (slots f true) proxy (start f r) =
    some (.normal inside,finish f r)
  continued : ∀ {A} (k : ObjectId → List Objects.Value → Store → Option (Outcome Unit A)),
    Called f r true k = k createdId [] (finish f r)
  normal : ∀ locale fields, Called f r true (allocateOptions locale fields) =
    some (.normal (.object (finish f r).nodes.length),
      ((finish f r).allocate (Intl.Options.Record.result locale fields)).2)
  noSupport : ∀ {A} (k : ObjectId → List Objects.Value → Store → Option (Outcome Unit A)),
    Called f r false k = some (.typeError,start f r)
  typeName : symbolType (.symbol r.id) = some ((bytes "symbol").map Char.toNat)
  descriptionIs : r.describe r.id = some description

theorem completed (f : Family) (r : Realm) : Completed f r := by
  have trace := forwarded f r
  have no : slots f true proxyId f.name = false := by cases f <;> kernel_rfl
  have readKey := (Intl.Legacy.inherited no trace.belongs).trans trace.readKey
  have yes : slots f true createdId f.name = true := (chained f r).brand true
  have entered : ∀ {A} (k : ObjectId → List Objects.Value → Store → Option (Outcome Unit A)),
      Called f r true k = k createdId [] (finish f r) := by
    intro A k
    rw [Called,Intl.Legacy.method,proxy,readKey]
    change Intl.enter (slots f true) f.name inside [] (finish f r) k = _
    rw [inside,Intl.enter,yes];rfl
  refine ⟨trace,get_iff.mpr ?_,get_iff.mpr ?_,Intl.Legacy.branded ?_,no,readKey,
    @entered,?_,?_,rfl,?_⟩
  · cases r <;> cases f <;> kernel_rfl
  · cases r <;> cases f <;> kernel_rfl
  · cases f <;> kernel_rfl
  · intro locale fields
    rw [entered];rfl
  · intro A k
    exact Intl.Legacy.rejects (o:=ops r) (f:=f) (enabled:=false) (v:=proxy) rfl no k
  · cases r <;> kernel_rfl

end Trap
end JsProof.Test262.IntlFallback
