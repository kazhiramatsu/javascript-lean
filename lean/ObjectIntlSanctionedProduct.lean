import ObjectIntlNumberUnitVisit

/-!
An arbitrary valid unit string fits the ECMAScript String model. This bound is derived from the sanctioned simple unit table. The compound spelling has no host-dependent normalization.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Sanctioned
open Values (Text)
open Catalogue (simple)
open NumberUnit
open Locales (text)
open Options (ascii)

def short (s : Text) := s.all (fun c => decide (c < 65536)) && decide (s.length ≤ 32)

theorem bounded {s} (inTable : s ∈ simple) :
    s.all (fun c => decide (c < 65536)) = true ∧ s.length ≤ 32 := by
  have all : simple.all short = true := by kernel_rfl
  rw [Values.checked_all] at all
  have hit := all s inTable
  rw [short,Bool.and_eq_true,decide_eq_true_eq] at hit
  exact hit

theorem allowed {s} (ok : Legal s) : Strings.allowed s = true := by
  rcases ok with one|⟨left,right⟩
  · obtain ⟨chars,len⟩ := bounded one
    rw [Strings.allowed,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨chars,Nat.le_trans len (by decide)⟩
  · obtain ⟨a,len⟩ := bounded left
    obtain ⟨b,len'⟩ := bounded right
    have p : per.all (fun c => decide (c < 65536)) = true := rfl
    rw [Strings.allowed,compound,List.all_append,List.all_cons,List.all_append,
      a,p,b,List.length_append,List.length_cons,List.length_append,
      Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨rfl,Nat.le_trans (Nat.add_le_add len
      (Nat.succ_le_succ (Nat.add_le_add_left len' per.length))) (by decide)⟩

structure Configured (s : Text) : Prop where
  permitted : Legal s
  execution : Executed (unitEntry s) .ready
  style : ResultField.Fresh "style" (some (text (ascii "unit")))
  unit : ResultField.Fresh "unit" (some (text s))

theorem configured {s} (ok : Legal s) : Configured s := by
  have valid : eligible (unitEntry s) = true := allowed ok
  have accepted : run (unitEntry s) = .ready := by
    change (if wellFormed s then Verdict.ready else .malformedUnit) = _
    rw [wellFormed_iff.mpr ok]
    rfl
  have result : Executed (unitEntry s) .ready := executes
    ((Bool.and_eq_true _ _).mpr ⟨valid,decide_eq_true accepted⟩)
  have output := result.input.observe rfl
  exact ⟨ok,result,output.style,output.unit⟩

end JsProof.Objects.Intl.Sanctioned
