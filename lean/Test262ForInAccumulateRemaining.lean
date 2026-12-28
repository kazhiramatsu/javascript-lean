import Test262ForInAccumulateRemove
import ObjectForInExact

/-!
Removal invalidates the general fixed-order guarantee. In this
profile only ca remains enumerable and unprocessed, both in the helper
and in the enclosing traversal. Prove that all complete nonrepeating
orders of surviving keys agree with the concrete enumerator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInAccumulate
open JsProof.Values (Text)
open JsProof.Objects (Heap)
open GeneratorMeta (ascii key str)
open ForOf.Lexical (num)
open ForInReturn (Trace Body Outcome)
open ForInEval (visit State fetch)
open Objects.ForIn (start)
open Objects.ForIn (Walk still Visible Step)

def pending (seen todo : List Text) : Objects.ForIn.Cursor :=
  ⟨some 0,seen,some todo⟩

/-- Both callers start with the same unmodified holder. The inner
call does not delete aa and only mutates the holder on ba. -/
theorem until_removal (p : Bool) (s : State) :
    Step (before p s) (start 0) (.emit aa (pending [aa] [ba,ca])) ∧
    deleteKey aa (before p s) = some (before p s) ∧
    Step (before p s) (pending [aa] [ba,ca]) (.emit ba (pending [ba,aa] [ca])) ∧
    deleteKey ba (before p s) = some (reduced p s) :=
  ⟨Objects.ForIn.step_iff.mp rfl,rfl,Objects.ForIn.step_iff.mp rfl,rfl⟩

/-- After the mutation, require only membership and uniqueness.
The holder receives no further changes. No ordering assumption is used. -/
def Remaining (h : Heap State) (seen rest : List Text) :=
  rest.Nodup ∧ ∀ k, k ∈ rest ↔ Visible h (some 0) k ∧ k ∉ seen

theorem visible_after (p : Bool) (s : State) (k : Text) :
    Visible (reduced p s) (some 0) k ↔ k = aa ∨ k = ca := by
  have w : Walk still (reduced p s) (start 0) [aa,ca] (reduced p s) := by
    cases p <;> exact Objects.ForIn.run_iff.mp ⟨6,rfl⟩
  rw [← (w.exact 0).2.2 k,List.mem_cons,List.mem_cons]
  constructor
  · rintro (x|y|z)
    · exact .inl x
    · exact .inr y
    · cases z
  · exact fun h => h.imp_right Or.inl

theorem ca_only {p s history rest}
    (seen : aa ∈ history) (fresh : ca ∉ history) (ok : Remaining (reduced p s) history rest) :
    rest = [ca] := by
  have single : ∀ k ∈ rest, k = ca := by
    intro k mem
    obtain ⟨vis,new⟩ := (ok.2 k).mp mem
    rcases (visible_after p s k).mp vis with eq|eq
    · cases eq; exact False.elim (new seen)
    · exact eq
  have has := (ok.2 ca).mpr ⟨(visible_after p s ca).mpr (.inr rfl),fresh⟩
  cases rest with
  | nil => cases has
  | cons first tail =>
    have eq := single first (.head _)
    subst first
    cases tail with
    | nil => rfl
    | cons later keys =>
      have eq := single later (.tail _ (.head _))
      subst later
      exact False.elim ((List.nodup_cons.mp ok.1).1 (.head _))

theorem ca_fresh {xs} (ok : Objects.ForIn.recorded ca xs = false) : ca ∉ xs := by
  intro yes
  have hit := Objects.ForIn.recorded_iff.mpr yes
  rw [ok] at hit
  cases hit

theorem all_orders {p s outer inner}
    (client : Remaining (reduced p s) [aa] outer)
    (helper : Remaining (reduced p s) [ba,aa] inner) :
    outer = [ca] ∧ inner = [ca] :=
  ⟨ca_only (.head _) (ca_fresh rfl) client,
   ca_only (.tail _ (.head _)) (ca_fresh rfl) helper⟩

end JsProof.Test262.ForInAccumulate
