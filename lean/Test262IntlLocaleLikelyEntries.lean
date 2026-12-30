import Test262IntlLocaleLikelyRows
import ObjectIntlEntryPairs
import ObjectIntlTagOrderEntries
import Test262Reflexivity

/-!
The dictionary loops read each own field exactly once in insertion order.
Object.entries allocates fresh dense pairs. Iterator binding reads both cells
and closes the array iterator through the shared primitive semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleLikely
open Values Objects


open Intl.Options (ascii)
open Intl.EntryPairs (Origin Visit)
open Intl.TagOrder (ordinary table keys)

def fields (ps : List Pair) : Enumerate.Fields :=
  ps.map fun p => (ascii p.input.text,Intl.Locales.text (ascii p.expected.text))

def dictionaries : Program → List (List Pair)
  | .convert => []
  | .likely => [maximal,minimal]
  | .remove => [short]

def ready (ps : List Pair) := ordinary (fields ps) &&
  decide ((fields ps).length ≤ Arrays.maxLength)

def Enumerated (ps : List Pair) : Prop :=
  ∀ (S : Type) (h : Heap S), Intl.BindPair.Chain h →
    let obj := table (some 0) (fields ps)
    ∃ t j ids, Visit (h.allocate obj).2 t h.nodes.length (fields ps) j ids

theorem listed {ps} (ok : ready ps = true) : Enumerated ps := by
  rw [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
  intro S h ch obj
  have order := keys (some 0) ok.1
  have start : Origin (h.allocate obj).2 h.nodes.length (fields ps) :=
    ⟨⟨Heap.allocate_preserves ch.root _,Heap.allocate_preserves ch.parentNode _,
      Heap.allocate_preserves ch.protoNode _⟩,ok.2,obj,h.node_allocate _,order⟩
  exact Intl.EntryPairs.visited start

theorem maximal_ready : ready maximal = true := by kernel_rfl
theorem minimal_ready : ready minimal = true := by kernel_rfl
theorem short_ready : ready short = true := by kernel_rfl

theorem enumerated (p : Program) : ∀ ps ∈ dictionaries p, Enumerated ps := by
  intro ps hit
  cases p with
  | convert => cases hit
  | likely =>
    rw [dictionaries,List.mem_cons,List.mem_singleton] at hit
    rcases hit with rfl|rfl
    exact listed maximal_ready
    exact listed minimal_ready
  | remove =>
    rw [dictionaries,List.mem_singleton] at hit
    rw [hit];exact listed short_ready

end JsProof.Test262.IntlLocaleLikely
