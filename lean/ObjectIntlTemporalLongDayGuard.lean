import ObjectIntlTemporalLongDayCalls
import ObjectIntlDateAccess

/-!
The optional availability guard cannot justify an empty run. Check all
eight membership tests on an ordinary resolved-options object. It may
have any prototype missing the queried names and with a null parent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalLongDay
open Options (ascii field)
open Digits.Access (literal Entries)
open NumberSpan (textValue)

def data (k v : String) : String × Value := (k,textValue (ascii v))
def requests := [data "weekday" "long",data "timeZone" "+00:00"]
def resolved := literal [data "locale" "en-US",data "calendar" "gregory",
  data "numberingSystem" "latn",data "timeZone" "+00:00",data "weekday" "long"]

def checks := ["era","year","month","day","hour","minute","second","timeZoneName"]
def clear (o : Object) (xs : List String) :=
  xs.all (fun k => (o.own (field k)).isNone)

inductive Exhausted {S : Type} (h : Heap S) (i : ObjectId) :
    Nat → List String → Prop
  | done : Exhausted h i pos []
  | miss {pos k ks} : Search h i (field k) 2 none →
      Exhausted h i (pos+1) ks → Exhausted h i pos (k::ks)

theorem misses {xs p pos} {S} {h : Heap S} {i}
    (record : h.node i = some resolved)
    (parent : h.node 0 = some p) (tail : p.prototype = none)
    (own : clear resolved xs = true) (root : clear p xs = true) :
    Exhausted h i pos xs := by
  induction xs generalizing pos with
  | nil => exact .done
  | cons k ks ih =>
    rw [clear,List.all_cons,Bool.and_eq_true,Option.isNone_iff_eq_none] at own root
    exact .miss (.parent record own.1 rfl (.missing parent root.1 tail)) (ih own.2 root.2)

theorem inspected {S} {h : Heap S} {i p}
    (record : h.node i = some resolved)
    (parent : h.node 0 = some p) (tail : p.prototype = none)
    (root : clear p checks = true) :
    Exhausted h i 0 checks :=
  misses record parent tail (by kernel_rfl) root

def witness : Heap Unit := ⟨[{},resolved],()⟩
theorem live : Exhausted witness 1 0 checks :=
  inspected (p:={}) rfl rfl rfl (by kernel_rfl)

end JsProof.Objects.Intl.TemporalLongDay
