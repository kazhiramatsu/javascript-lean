import ObjectIntlDigitsAccess
import ObjectIntlBound
import ObjectIntlDatePrimitive

/-!
Pure option reads and receiver identity for a fresh Intl.DateTimeFormat.
Repeated accesses to the bound format getter, with either legacy mode,
capture the original receiver and share one function. Date input conversion
is valid with the original brand and with the cached receiver brand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateAccess
open Bound (State create getter Fallback brand)
open Digits.Access (Entries literal Walk)
open DatePrimitive (millis ops)

def Received (proto fn : ObjectId) (h : State) : Prop :=
  let (owner,t) := create .date proto h
  h.node owner = none ∧ brand t owner Service.dateTime.name = true ∧
  ∀ (mode : Bool) (fallback : Fallback), ∃ f u,
    getter .date fn mode fallback (.object owner) t = (.normal (.object f),u) ∧
    t.node f = none ∧ u.extra.captures f = some (.date,owner) ∧
    brand u owner Service.dateTime.name = true ∧
    ∀ b g, getter .date fn b g (.object owner) u = (.normal (.object f),u)

theorem received (proto fn : ObjectId) (h : State) : Received proto fn h := by
  obtain ⟨fresh,_,hit⟩ := Bound.created .date proto h
  obtain ⟨new,_,cached,stored,_⟩ :=
    Bound.remembered .date fn (create .date proto h).1 (create .date proto h).2
  exact ⟨fresh,Bound.initialized hit,fun mode fallback =>
    ⟨_,_,Bound.first hit _ mode fallback,new,stored,Bound.initialized cached,
      fun b g => Bound.reused cached fn b g⟩⟩

def Visited (entries : Entries) := ∀ {h : State} (call : Calls Bound.Data)
    {i : ObjectId}, h.node 0 = some {} → h.node i = some (literal entries) →
    Walk call h i (literal entries) (Options.names .dateTime)

theorem visited (entries) : Visited entries :=
  fun {_} call {_} root node => Digits.Access.walk call root node (Digits.Access.plain entries) _

end JsProof.Objects.Intl.DateAccess
