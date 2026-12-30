import ObjectIntlLocaleFallback
import ObjectIntlResolved

/-!
The no-extension, usage-sort path through InitializeCollator, ResolveLocale
and resolvedOptions().collation. Other fields are not read. Availability,
the choice of BestFit locale and collation lists are abstract data. Each
option in this fragment is one well-formed lowercase Unicode type subtag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleLookup
open Values (Text)
open Options (ascii field)
open Options.Record (result)

def coKey := field "collation"
def keyUnit (n : Nat) := decide (97 ≤ n ∧ n ≤ 122 ∨ 48 ≤ n ∧ n ≤ 57)
def valid (x : Text) := decide (3 ≤ x.length ∧ x.length ≤ 8) && x.all keyUnit
def choose (r : Row) (x : Text) :=
  if valid x then
    some (if LocaleNumerals.has x r.raw then x else ascii "default")
  else none

theorem keeps {r : Row} {x} (item : x ∈ r.sorted) (proper : valid x = true) :
    choose r x = some x ∧ x ≠ ascii "standard" ∧ x ≠ ascii "search" := by
  have available := r.permutation.mem_iff.mp item
  refine ⟨?_,r.reserved x available⟩
  rw [choose, proper,LocaleNumerals.has_iff.mpr available]; rfl

/-- The only option property and the projected resolvedOptions record. -/
def input (v : Text) : Object := ({} : Object).put coKey (.fresh (Locales.text v))
def output (name : String) (v : Text) := result (ascii name) [("collation",v)]

theorem option_get {S : Type} (h : Heap S) (v : Text) (call : Calls S) :
    let i := h.nodes.length
    let t := (h.allocate (input v)).2
    Get call t i coKey (.object i) 1 (.normal (Locales.text v),t) := by
  have own : (input v).own coKey = some (.fresh (Locales.text v)) := Object.own_put _ _ _
  exact ⟨_,.own (h.node_allocate _) own,.data⟩

theorem result_get {S : Type} (h : Heap S) (name : String) (v : Text) (call : Calls S) :
    let i := h.nodes.length
    let t := (h.allocate (output name v)).2
    Get call t i coKey (.object i) 1 (.normal (Locales.text v),t) := by
  have own : (output name v).own coKey = some (.fresh (Locales.text v)) := Object.own_put _ _ _
  exact ⟨_,.own (h.node_allocate _) own,.data⟩

def resolve (d : Data) (r : Request) (v : Text) :=
  let name := (d.collator.best r.base.name).getD d.defaultLocale
  (choose (d.table name) v).map (output name)

structure Active (d : Data) (r : Request) : Prop where
  simple : r.keyword = .absent
  meaningful : r.base.language ≠ "und"
  matchable : d.collator.available r.base.name = true
  matched : d.collator.lookup r = some r.base.name
  fitted : d.collator.best r.base.name = some r.base.name
  proper : ∀ v ∈ (d.table r.base.name).raw, valid v = true

theorem row {d r} (act : Active d r) (e : Edition) :
    d.co r e = (d.table r.base.name).sorted := by
  rw [Data.co,act.simple]
  cases e with
  | draft => rw [Data.selected,act.matched]
  | published => rw [Data.selected,ite_eq_right act.meaningful,act.matched]; rfl

theorem enabled {d r} (act : Active d r) :
    d.collator.filtered r .absent = [r.raw] := by
  rw [(filtered ..).2,fit,act.fitted]; rfl

theorem resolved {d r} (act : Active d r) {e v} (hit : v ∈ d.co r e) :
    resolve d r v = some (output r.base.name v) ∧
    v ≠ ascii "standard" ∧ v ≠ ascii "search" := by
  rw [row act] at hit
  have rhs := keeps hit (act.proper _ ((d.table _).permutation.mem_iff.mp hit))
  rw [resolve,act.fitted]
  change (choose (d.table r.base.name) v).map _ = _ ∧ _
  rw [rhs.1]
  exact ⟨rfl,rhs.2⟩

end JsProof.Objects.Intl.LocaleLookup
