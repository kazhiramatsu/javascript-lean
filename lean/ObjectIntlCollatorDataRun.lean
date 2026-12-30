import ObjectIntlCollatorData
import ValueDomain

/-!
A successful sort certificate proves both existence and uniqueness
for every actual comparator respecting the stated finite weights. Reads
and writes are projected to a fresh dense literal and a stable output.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorData
open Values (Text checked_all)
open CollatorSort (Order CallsAs View key Observations Sorted transfer callsAs)
open ArraySort (sorted sorted_iff Ordered Executes)
open ArraySort.Dense (ops request)
open ArrayCallback.Dense (buffer)
variable {w : Weight} {xs expected : List Text}

def ordered (w : Weight) (xs ys : List Text) : Bool :=
  match sorted (key (model w) (values xs)) (values xs) with
  | none => false
  | some zs => decide (zs = values ys)

theorem project {w xs ys} (test : ordered w xs ys = true) :
    Sorted (model w) (values xs) (values xs) (values ys) := by
  rw [ordered] at test
  split at test
  · contradiction
  next zs exactSort =>
    rw [decide_eq_true_eq] at test
    rw [← test]
    exact sorted_iff.mp exactSort

def verify (w : Weight) (xs ys : List Text) : Bool :=
  decide (2 ≤ xs.length) && decide (xs.length ≤ Arrays.maxLength) && xs.all Strings.allowed &&
    ordered w xs ys

def output (call : Calls Unit) (h : Heap Unit) (proto cmp : Nat)
    (o : Order) (xs ys : List Text) : Prop :=
  let vs := values xs
  let (i,t) := h.allocate (buffer (some proto) vs)
  ∃ u, Executes (ops call cmp (key o vs)) t (request i cmp) (.normal (.object i),u) vs.length ∧
    Observations call u i (values ys)

structure Tested (o : Order) (xs ys : List Text) : Prop where
  calls : CallsAs o (values xs)
  order : Sorted o (values xs) (values xs) (values ys)
  unique : ∀ alternatives, Sorted o (values xs) (values xs) alternatives →
    alternatives = values ys
  action : ∀ call h proto cmp, output call h proto cmp o xs ys

structure Checked (w : Weight) (xs ys : List Text) : Prop where
  nonempty : 2 ≤ xs.length
  reference : Tested (model w) xs ys
  runs : ∀ o, Conforms w xs o → Tested o xs ys

theorem verified (yes : verify w xs expected = true) : Checked w xs expected := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq,checked_all] at yes
  obtain ⟨⟨⟨enough,fits⟩,valid⟩,ok⟩ := yes
  have chosen := project ok
  have bound : (values xs).length ≤ Arrays.maxLength := by
    rw [values,List.length_map];exact fits
  have inputs : CollatorSort.Inputs (values xs) := by
    intro x m
    obtain ⟨v,k,e⟩ := footprint m
    exact ⟨v,e,valid _ k⟩
  have proof (o : Order) (actual : Sorted o (values xs) (values xs) (values expected)) :
      Tested o xs expected := by
    refine ⟨callsAs o inputs,actual,fun _ alt => Ordered.unique alt actual,?_⟩
    intro call h proto cmp
    have view := CollatorSort.bufferView (Heap.node_allocate h (buffer (some proto) (values xs))) bound
    obtain ⟨u,action,after,_⟩ := CollatorSort.execute call cmp view actual
    exact ⟨u,action,after.reads call⟩
  exact ⟨enough,proof _ chosen,
    fun o hyp => proof o (transfer chosen (List.Perm.refl _) (agrees hyp))⟩

end JsProof.Objects.Intl.CollatorData
