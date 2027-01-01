import JExecutionEraseSigned
import JComposition

/-! Compositional forward simulation. The unrestricted target adds
two signed-zero uses to JTyped. The two raw permissions are separate:
`extra` controls representation corrections in JEraseExtra and `signed`
controls only the two residual length tests. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Erasure.Repaired
open Concrete Typed Values


abbrev Projection (cfg : Input) : Prop :=
  ∀ {g xs}, Execution.Applies cfg g xs → ReferenceStep cfg g xs

/-- Preserve whole-judgment holes. In particular a plug cannot replace
a child's post-state or alter the visible completion. -/
inductive Extended (cfg : Input) (need : Judgment → Prop) : Judgment → Prop where
  | hole : need g → Extended cfg need g
  | infer : ReferenceStep cfg g xs → (∀ x ∈ xs, Extended cfg need x) → Extended cfg need g

abbrev Complete (cfg : Input) := Extended cfg (fun _ => False)

variable {cfg : Input} {p q P : Judgment → Prop} {g : Judgment}

theorem Projection.forwardOpen (step : Projection cfg) (h : Execution.Open cfg p g) :
    Extended cfg p g := by
  induction h with
  | hole x => exact .hole x
  | infer a _ ih => exact .infer (step a) ih

theorem Projection.forward (step : Projection cfg) (h : Execution.Derives cfg g) :
    Complete cfg g :=
  step.forwardOpen (Execution.Open.embed h)

theorem Extended.plug (h : Extended cfg p g)
    (supply : ∀ j, p j → Extended cfg q j) : Extended cfg q g := by
  induction h with
  | hole x => exact supply _ x
  | infer r _ ih => exact .infer r ih

theorem Extended.fromTyped (u : Typed.Derives cfg g) : Extended cfg p g := by
  induction u with
  | infer r _ ih => exact .infer (.inl r) ih

/-- A discrepancy reachable by following actual children. At the
witness node the repaired rule is applicable, with derivable children,
and the signed-zero rule has the very same conclusion and children. -/
inductive ReachesZero (cfg : Input) : Judgment → Prop where
  | here {top : Judgment} {xs : List Judgment} : ZeroStep top xs → (∀ x ∈ xs, Execution.Derives cfg x) → ReachesZero cfg top
  | viaChild {top child : Judgment} {xs : List Judgment} : Execution.Applies cfg top xs → (∀ x ∈ xs, Execution.Derives cfg x) →
    child ∈ xs → ReachesZero cfg child → ReachesZero cfg top

theorem ReachesZero.execution (d : ReachesZero cfg g) : Execution.Derives cfg g := by
  cases d with
  | here z kids => exact .infer (z.execution cfg) kids
  | viaChild r kids _ _ => exact .infer r kids

/-- The disjunction is inclusive. Nondeterminism may provide another
reference derivation of the same judgment. -/
theorem Projection.agreeOrWitness (step : Projection cfg) (d : Execution.Derives cfg g) :
    Typed.Derives cfg g ∨ ReachesZero cfg g := by
  induction d with
  | @infer root xs r kids ih =>
    rcases step r with old | zero
    · by_cases h : ∃ child ∈ xs, ReachesZero cfg child
      · obtain ⟨child,hx,reaches⟩ := h
        exact .inr (.viaChild r kids hx reaches)
      · exact .inl (.infer old fun x hx =>
          (ih x hx).resolve_right (fun k => h ⟨x,hx,k⟩))
    · exact .inr (.here zero kids)

/-- The only local obstruction to the typed projection established here
is a concrete signed-zero use. No claim that every derivation of the
same result must contain this step is needed. -/
inductive WithoutSignedZero (cfg : Input) : Judgment → Prop where
  | infer : Execution.Applies cfg top xs → ¬ZeroStep top xs →
      (∀ x ∈ xs, WithoutSignedZero cfg x) → WithoutSignedZero cfg top

theorem WithoutSignedZero.execution (d : WithoutSignedZero cfg g) : Execution.Derives cfg g := by
  induction d with
  | infer r _ _ ih => exact .infer r ih

theorem WithoutSignedZero.reference (step : Projection cfg) (d : WithoutSignedZero cfg g) : Typed.Derives cfg g := by
  induction d with
  | infer r free _ ih => exact .infer ((step r).resolve_right free) ih

structure Invariant (cfg : Input) (P : Judgment → Prop) : Prop where
  descend : ∀ {j xs}, P j → Execution.Applies cfg j xs → ∀ x ∈ xs, P x
  noZero : ∀ {j xs}, P j → ZeroStep j xs → False

theorem Invariant.withoutSignedZero (h : Invariant cfg P)
    (d : Execution.Derives cfg g) (entry : P g) : WithoutSignedZero cfg g := by
  induction d with
  | infer r _ ih =>
    exact .infer r (h.noZero entry) (fun x hx => ih x hx (h.descend entry r x hx))

/-- Projected derivations mention no typed binders. A raw signed-zero
step still requires its entire subtree with the same permission bits. -/
inductive Projected (cfg : Input) (extra signed check : Bool) : Goal T → Prop where
  | usual : Link (model cfg) b j ys → (b = true → extra = true) →
    (check = true → allowed cfg j = true) →
    (∀ x ∈ ys, Projected cfg extra signed check x) → Projected cfg extra signed check j
  | zero : RawZero cfg j ys → signed = true →
    (check = true → allowed cfg j = true) →
    (∀ x ∈ ys, Projected cfg extra signed check x) → Projected cfg extra signed check j

variable {extra signed check : Bool} {j : Goal T}

theorem Projected.ofTarget (d : Target cfg extra check j) :
    Projected cfg extra signed check j := by
  induction d with
  | infer r b ok _ ih => exact .usual r b ok ih

theorem Projected.target (d : Projected cfg extra false check j) :
    Target cfg extra check j := by
  induction d with
  | usual r b ok _ ih => exact .infer r b ok ih
  | zero _ e _ _ _ => contradiction

theorem nonsigned : Projected cfg extra false check j ↔ Target cfg extra check j :=
  ⟨Projected.target,Projected.ofTarget⟩

theorem original : Projected cfg false false false j ↔ JSCert.Derives (model cfg) j :=
  nonsigned.trans target_legacy

theorem originalChecked : Projected cfg false false true j ↔ Concrete.Checked cfg j :=
  nonsigned.trans target_checked

/-- Local representation obligations for admissible executions. A
witness records the original binder sorts and any exposed payloads.
Neither side requires the target step or target derivations as input. -/
structure Transport (db : Table cfg) (extra signed check : Bool)
    (P : Judgment → Prop) : Prop where
  usual : ∀ {j xs}, P j → Execution.Applies cfg j xs → Typed.Applies cfg j xs →
    ∃ b, db.use b j xs ∧ (b = true → extra = true)
  zero : ∀ {j xs}, P j → ZeroStep j xs → ZeroUse j xs ∧ signed = true
  ready : ∀ {j}, P j → check = true → allowed cfg (erase j) = true
  descend : ∀ {j xs}, P j → Execution.Applies cfg j xs → ∀ x ∈ xs, P x

theorem Transport.invariant {db : Table cfg} (h : Transport db extra false check P) :
    Invariant cfg P := by
  refine ⟨h.descend,?_⟩
  intro j xs ok z
  exact Bool.false_ne_true (h.zero ok z).2

theorem Transport.raw {db : Table cfg} (h : Transport db extra signed check P)
    (step : Projection cfg) (d : Execution.Derives cfg g) (entry : P g) :
    Projected cfg extra signed check (erase g) := by
  induction d with
  | @infer g xs r _ ih =>
    have kids : ∀ y ∈ xs.map erase, Projected cfg extra signed check y := by
      intro y member
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp member
      exact ih x hx (h.descend entry r x hx)
    rcases step r with old | residual
    · obtain ⟨b,use,permit⟩ := h.usual entry r old
      exact .usual (db.projects use).2 permit (h.ready entry) kids
    · obtain ⟨use,allowed⟩ := h.zero entry residual
      exact .zero (use.projects cfg).2 allowed (h.ready entry) kids

end JsProof.JSCert.Erasure.Repaired

#print axioms JsProof.JSCert.Erasure.Repaired.Projection.forwardOpen
#print axioms JsProof.JSCert.Erasure.Repaired.Projection.forward
#print axioms JsProof.JSCert.Erasure.Repaired.Extended.plug
#print axioms JsProof.JSCert.Erasure.Repaired.Extended.fromTyped
#print axioms JsProof.JSCert.Erasure.Repaired.ReachesZero.execution
#print axioms JsProof.JSCert.Erasure.Repaired.Projection.agreeOrWitness
#print axioms JsProof.JSCert.Erasure.Repaired.WithoutSignedZero.execution
#print axioms JsProof.JSCert.Erasure.Repaired.WithoutSignedZero.reference
#print axioms JsProof.JSCert.Erasure.Repaired.Invariant.withoutSignedZero
#print axioms JsProof.JSCert.Erasure.Repaired.Projected.ofTarget
#print axioms JsProof.JSCert.Erasure.Repaired.Projected.target
#print axioms JsProof.JSCert.Erasure.Repaired.nonsigned
#print axioms JsProof.JSCert.Erasure.Repaired.original
#print axioms JsProof.JSCert.Erasure.Repaired.originalChecked
#print axioms JsProof.JSCert.Erasure.Repaired.Transport.invariant
#print axioms JsProof.JSCert.Erasure.Repaired.Transport.raw
