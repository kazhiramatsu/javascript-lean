import Test262IntlCollatorIgnoredRead
import Test262IntlCollatorSortRun
import ObjectIntlCollatorSortSequence

/-!
All table entries, in object iteration order. Distinct instances are
required to agree only on the finite input order. The rank proof then
covers every comparator schedule compatible with a stable sort.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorIgnored
open Values Objects


open Intl.CollatorIgnored
open Intl.CollatorSort
open Intl
open ArrayCallback.Dense (buffer)

def verify (p : Program) := (!p.inputs.isEmpty && decide (p.inputs.length ≤ Arrays.maxLength)) &&
  p.inputs.all Strings.allowed && Valid p.table && !(probes p.table).isEmpty

def domain (p : Program) := p.inputs.map Compare.text

structure Orders where
  initial : Order
  make : Probe → Order

def Rounds (d : Orders) (p : Program) := (probes p.table).map d.make

def Compatible (p : Program) (d : Orders) :=
  ∀ x ∈ probes p.table, Agrees d.initial (d.make x) (domain p)

theorem signs {p d} (consistent : Compatible p d) :
    ∀ q ∈ Rounds d p, Agrees d.initial q (domain p) := by
  unfold Rounds
  unfold Compatible at consistent
  generalize probes p.table = xs at *
  induction xs with
  | nil => intro _ h;cases h
  | cons x xs ih =>
    intro q h
    cases h with
    | head => exact consistent _ (.head _)
    | tail _ e => exact ih (fun y hy => consistent _ (.tail _ hy)) q e

def initial (proto : Nat) (h : Heap Unit) (p : Program) :=
  (h.allocate (buffer (some proto) (domain p))).2

structure Passed (p : Program) : Prop where
  nonempty : p.inputs.isEmpty = false ∧ (probes p.table).isEmpty = false
  helper : ∀ c : Context, Intl.CurrencyBase.getLocaleBaseName c.base.tag = some c.base.tag
  order : ∀ proto, TableOrder proto p.table
  resolved : ∀ c, ∀ x ∈ probes p.table, Same c x
  cache : Cached
  execution : ∀ d, Compatible p d → ∀ (h : Heap Unit) call proto ref actual,
    ∃ ys t, Sequence call proto ref actual h.nodes.length d.initial (domain p) ys
      (Rounds d p) (initial proto h p) t

theorem verified {p} (ok : verify p = true) : Passed p := by
  simp only [verify,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨notEmpty,small⟩,valid⟩,rows⟩,someRows⟩ := ok
  have size : (domain p).length ≤ Arrays.maxLength := by
    rw [domain,List.length_map];exact small
  refine ⟨⟨notEmpty,someRows⟩,fun _ => Intl.CollatorRequested.helper _,
    ordered rows,fun c x m => same ((ordered rows none).values x m) c,cached,?_⟩
  intro d agree h call proto ref actual
  exact sequence call proto ref actual (IntlCollatorSort.inputs valid)
    (bufferView (Heap.node_allocate h (buffer (some proto) (domain p))) size) (signs agree)

end JsProof.Test262.IntlCollatorIgnored
