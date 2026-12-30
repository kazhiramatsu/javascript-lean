import ObjectIntlTagBaseBody
import ObjectIntlTagOrderEntries

/-!
Both passes start with separate own-name allocations. All service calls,
result arrays, reads and expected outcomes see successor heaps. No second
pass can start until the helper pass completes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TagBase
open Values (Text)
open ArrayCallback.Dense.Effects (Keeps)
open Enumerate (Fields Visible)
open TagOrder (table ordinary)
open Locales (text)

abbrev Pairs := List (Text × Text)
def fields (rows : Pairs) : Fields := rows.map fun xy => (xy.1,text xy.2)

def admissible (xs : Pairs) :=
  ordinary (fields xs) && decide ((fields xs).length ≤ Arrays.maxLength) && xs.all positive

structure Good (xs : Pairs) : Prop where
  keys : ordinary (fields xs) = true
  bound : (fields xs).length ≤ Arrays.maxLength
  values : ∀ x ∈ xs, Matched x.1 x.2
  ready : ∀ x ∈ fields xs, ∃ t, x.2 = text t ∧ reference t = true ∧ Matched x.1 t

theorem lookup {xs : Pairs} {pair : Text × Value} (mem : pair ∈ fields xs) :
    ∃ p ∈ xs, (p.1,text p.2) = pair := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    cases mem with
    | head => exact ⟨_,.head _,rfl⟩
    | tail _ later =>
      obtain ⟨p,member,eq⟩ := ih later
      exact ⟨p,.tail _ member,eq⟩

theorem good {xs : Pairs} (ok : admissible xs = true) : Good xs := by
  rw [admissible,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  have pass := ok.2
  have tested : ∀ x ∈ xs, positive x = true := by
    clear ok
    induction xs with
    | nil => intro _ bad;cases bad
    | cons x xs ih =>
      rw [List.all_cons,Bool.and_eq_true] at pass
      intro y mem
      cases mem with
      | head => exact pass.1
      | tail _ hit => exact ih pass.2 y hit
  refine ⟨ok.1.1,ok.1.2,fun x h => matched (tested x h),?_⟩
  intro pair inside
  obtain ⟨p,member,rfl⟩ := lookup inside
  have data := tested p member
  exact ⟨p.2,rfl,(Bool.and_eq_true _ _ |>.mp data).1,matched data⟩

variable {S : Type} {h : Heap S} {i : Nat} {xs : Pairs} {o : Object}

structure Both (xs : Pairs) (call : Calls S) (ops : Strings.Ops S) (f : Arrays.Factory S)
    (i first second p q : Nat) (h t : Heap S) : Prop where
  phases : ∃ u, Enumerated call f (inspect call i) i first (fields xs) h u ∧
    Enumerated call f (compare call ops p q i) i second (fields xs) u t
  preserves : Keeps h t

def Passes (xs : Pairs) : Prop :=
  ∀ {S : Type} (call : Calls S) (ops : Strings.Ops S) (f : Arrays.Factory S)
    (h : Heap S) proto first second p q, ∃ t,
      Both xs call ops f h.nodes.length first second p q
        (h.allocate (table proto (fields xs))).2 t

theorem passes (ok : Good xs) : Passes xs := by
  intro S call ops f h proto first second p q
  let i := h.nodes.length
  let o := table proto (fields xs)
  obtain ⟨order,own⟩ := TagOrder.keys proto ok.keys
  have a : Acts (inspect call i) i first o (fields xs) := by
    intro x mem u node j k
    obtain ⟨v,eq,allowed,_⟩ := ok.ready x mem
    have here := own x mem
    rw [eq] at here
    exact ⟨_,inspect_one call j first k node here allowed,fun z => z⟩
  have b : Acts (compare call ops p q i) i second o (fields xs) := by
    intro x mem u node j k
    obtain ⟨v,eq,_,done⟩ := ok.ready x mem
    have here := own x mem
    rw [eq] at here
    exact ⟨_,compare_one call ops j second k p q node here done,saved p u x.1 v⟩
  have allocated := h.node_allocate o
  obtain ⟨u,initial⟩ := enumerated call f allocated order ok.bound a
  obtain ⟨t,final⟩ := enumerated call f (initial.keeps allocated) order ok.bound b
  exact ⟨t,⟨u,initial,final⟩,fun x => final.keeps (initial.keeps x)⟩

end JsProof.Objects.Intl.TagBase
