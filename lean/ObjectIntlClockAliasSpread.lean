import ObjectIntlClockAliasChoice
import ObjectIntlDateOffsetReject

/-!
Property spread uses the source object's own string keys and fresh
writable enumerable configurable descriptors. Reading these keys does
not modify the base object. Both overrides occur after the spread.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ClockAlias
open Values (Text)
open Options (ascii field)
open Catalogue (Zone Zones)
open NamedZone (Edition select)

open Digits.Access (Entries literal Walk put)
open Locales (text)

def setting (k v : String) := (k,text (ascii v))
def entries := [setting "timeZoneName" "long",setting "year" "numeric",
  setting "month" "long",setting "day" "numeric",setting "hour" "numeric",
  setting "minute" "numeric"]
def source := literal entries
def order := entries.map Prod.fst
def options (side : Bool) : Entries := entries ++ [("timeZone",text (india side))]

inductive Copies : Object → Entries → Object → Prop
  | done : Copies o [] o
  | put {o t k v rest} : source.own (field k) = some (.fresh v) →
      Copies (o.put (field k) (.fresh v)) rest t → Copies o ((k,v)::rest) t

theorem copied : Copies {prototype:=some 0} entries source :=
  .put rfl (.put rfl (.put rfl (.put rfl (.put rfl (.put rfl .done)))))

structure Spread (side : Bool) : Prop where
  keys : source.ownKeys = order.map field
  gets : ∀ (h : Heap Unit) i call, h.node 0 = some {} → h.node i = some source →
    Walk call h i source order
  writes : Copies {prototype:=some 0} entries source
  overrideChoice : source.put (field "timeZone") (.fresh (text (india side))) =
    literal (options side)
  selects : (literal (options side)).own (field "timeZone") =
    some (.fresh (text (india side)))
  reads : DateAccess.Visited (options side)
  tag : Canonical.collectInput Canonical.Box.ops Filter.before (text (ascii "en")) =
    some (.normal [ascii "en"],DateOffset.after true)

theorem spread (side) : Spread side := by
  refine ⟨by kernel_rfl,fun _ _ call root node =>
    Digits.Access.walk call root node (Digits.Access.plain _) _,copied,rfl,?_,
    DateAccess.visited _,DateOffset.collected true⟩
  exact Object.own_put ..

end JsProof.Objects.Intl.ClockAlias
