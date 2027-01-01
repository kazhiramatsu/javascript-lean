import JSiteVisibleRules
import JSiteMachine

/-!
The generated family proofs check input propagation before each later
child can use a previous child's answer. Here we discharge the local
hypotheses by induction. Visible checks concern judgments, not individual
temporary terms in a failed search for a rule instance.
-/
namespace JsProof.JSCert.Typed.Total.Site.Visible
open Concrete Inspection
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {cfg : Input} {g q : Judgment} {need : Inspection.Needs}

/-- No premise about the answer appears in this open derivation. -/
inductive Block (cfg : Input) (need : Inspection.Needs) : Judgment → Prop where
  | hole : need j → Block cfg need j
  | infer : Scope j → Execution.Applies cfg j xs → (∀ x ∈ xs, Block cfg need x) → Block cfg need j

theorem unpack (ok : defined g = true) : Inputs g ∧ Output g := by
  cases g <;> simp only [defined,Bool.and_eq_true] at ok
  case javascript => exact ok
  all_goals exact ⟨⟨ok.1.1.1,ok.1.1.2,ok.1.2⟩,ok.2⟩

theorem inspect (table : ParserOK cfg) (block : Block cfg need g) (entry : Inputs g)
    (holes : ∀ x, need x → Inputs x → Output x) : Inspection.Open cfg need g := by
  induction block with
  | hole hit => exact .hole (combine entry (holes _ hit entry)) hit
  | @infer j xs scope rule _ ih =>
    have prior : Hypotheses xs := fun x mem input =>
      (unpack (ih x mem input).definedGoal).2
    obtain ⟨result,checked⟩ := transferRule table rule scope entry prior
    exact .infer (combine entry result) rule (fun x h => ih x h (checked x h))

theorem scopedBlock (d : Tree (Execution.Applies cfg) Scope g) : Block cfg need g := by
  induction d with
  | infer scope r _ ih => exact .infer scope r ih

theorem checked (table : ParserOK cfg) (entry : Inputs g)
    (d : Tree (Execution.Applies cfg) Scope g) : Certified cfg g :=
  Inspection.Open.close_iff.mp
    (inspect table (scopedBlock d) entry (fun _ h => False.elim h))

theorem scheduled (table : ParserOK cfg) (entry : Inputs g)
    (d : Tree (Execution.Applies cfg) Scope g) :
    Inspection.Steps cfg (fun _ => False) [g] [] :=
  Inspection.closed_machine_iff.mpr (checked table entry d)

theorem default_checked (entry : Inputs g) (d : Tree (Execution.Applies {}) Scope g) :
    Certified {} g := checked defaultParser entry d

theorem scoped_inputs (d : Tree (Execution.Applies cfg) Invariant.InputOK g) :
    Inputs g ∧ Tree (Execution.Applies cfg) Scope g := by
  induction d with
  | infer ok r _ ih =>
    exact ⟨SiteModel.input_clean (SiteModel.input_rep ok),
      .infer (scope_of_input ok) r (fun x h => (ih x h).2)⟩

theorem checked_inputs (table : ParserOK cfg) (d : Tree (Execution.Applies cfg) Invariant.InputOK g) :
    Certified cfg g :=
  checked table (scoped_inputs d).1 (scoped_inputs d).2

def Foreign : Judgment → Prop
  | .expr _ _ e _ =>
    e.val.ok = true ∧ ∃ v, e.val = (F.spec_to_boolean_1 v).val ∧
      ∃ i, v.val = .val (.symbol i)
  | @Judgment.spec a _ _ e _ =>
    e.val.ok = true ∧ a = .t_descriptor ∧
      ∃ (s : State) (v : E .t_value) (l : E .t_object_loc) (d : E .t_descriptor),
        (e.val = (F.spec_to_descriptor_1c_3 (F.out_ter_2 s v) l d).val ∨
         e.val = (F.spec_to_descriptor_2c_3 (F.out_ter_2 s v) l d).val ∨
         e.val = (F.spec_to_descriptor_4c_3 (F.out_ter_2 s v) l d).val) ∧
        ∃ i, v.val = .val (.symbol i)
  | _ => False

theorem foreign_iff (j : Judgment) : Foreign j ↔ ¬ Scope j := by
  cases j <;> simp [Scope, Foreign, Ordinary, Classical.not_forall]

/-- The input at the offending node occurs in a real derivation. Every
sibling is supplied, even in the presence of several derivations. -/
inductive Encounter (cfg : Input) : Judgment → Judgment → Prop where
  | here : Foreign j → Execution.Derives cfg j → Encounter cfg j j
  | descend : Scope j → Execution.Applies cfg j xs →
      (∀ x ∈ xs, Execution.Derives cfg x) → x ∈ xs → Encounter cfg x bad → Encounter cfg j bad

theorem encounter_focus (path : Encounter cfg g q) :
    Execution.Derives cfg g ∧ Execution.Derives cfg q ∧ Foreign q ∧ ¬ Invariant.InputOK q := by
  induction path with
  | here bad d => exact ⟨d,d,bad,fun h => (foreign_iff _).mp bad (scope_of_input h)⟩
  | descend _ r ds _ _ ih => exact ⟨.infer r ds,ih.2⟩

theorem split_scope (d : Execution.Derives cfg g) :
    Tree (Execution.Applies cfg) Scope g ∨ ∃ q, Encounter cfg g q := by
  induction d with
  | @infer j xs r ds ih =>
    by_cases ok : Scope j
    · by_cases good : ∀ x ∈ xs, Tree (Execution.Applies cfg) Scope x
      · exact .inl (.infer ok r good)
      · obtain ⟨x,h⟩ := Classical.not_forall.mp good
        obtain ⟨mem,missing⟩ := Classical.not_imp.mp h
        obtain ⟨bad,path⟩ := (ih x mem).resolve_left missing
        exact .inr ⟨bad,.descend ok r ds mem path⟩
    · exact .inr ⟨j,.here ((foreign_iff j).mpr ok) (.infer r ds)⟩

theorem execution_iff (table : ParserOK cfg) (entry : Inputs g) :
    Execution.Derives cfg g ↔ Certified cfg g ∨ ∃ q, Encounter cfg g q := by
  constructor
  · intro d
    exact (split_scope d).imp_left (checked table entry)
  · rintro (d|⟨_,p⟩)
    · exact (certify d).1
    · exact (encounter_focus p).1

theorem machine_iff (table : ParserOK cfg) (entry : Inputs g) :
    Execution.Steps cfg (fun _ => False) [g] [] ↔
      Inspection.Steps cfg (fun _ => False) [g] [] ∨ ∃ q, Encounter cfg g q := by
  rw [Execution.closed_machine_iff,Inspection.closed_machine_iff,execution_iff table entry]

theorem justified (table : ParserOK cfg) (entry : Inputs g)
    (run : Execution.Derives cfg g) (notChecked : ¬ Certified cfg g) :
    ∃ q, Encounter cfg g q ∧ Execution.Derives cfg q ∧ Foreign q ∧ ¬ Invariant.InputOK q := by
  obtain ⟨q,path⟩ := ((execution_iff table entry).mp run).resolve_left notChecked
  exact ⟨q,path,(encounter_focus path).2⟩

end JsProof.JSCert.Typed.Total.Site.Visible
