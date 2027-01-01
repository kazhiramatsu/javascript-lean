import JEraseExtra

/-! Composition of one-step projections along entire typed proof trees.

The two switches are independent. A false supplement bit admits only
unmodified JRules. A true checking bit requires raw input readiness at
every node. The supplemental relation records representation changes,
and deliberately makes no refinement claim for JExecution. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 13000
set_option Elab.async false

namespace JsProof.JSCert.Erasure
open Concrete Typed


/-- A use supplies typed premises and local data shape checks. The
projections below are proved for the concrete generated table. -/
structure Table (cfg : Input) where
  use : Bool → Judgment → List Judgment → Prop
  projects : ∀ {b g xs}, use b g xs →
    Typed.Applies cfg g xs ∧ Link (model cfg) b (erase g) (xs.map erase)

/-- A finite typed tree for which every use can be transported. A
supplementary use is impossible under the policy `extra = false`. -/
inductive Tracked {cfg : Input} (db : Table cfg) (extra check : Bool) : Judgment → Prop where
  | infer : db.use b g xs → (b = true → extra = true) →
    (check = true → allowed cfg (erase g) = true) →
    (∀ x ∈ xs, Tracked db extra check x) → Tracked db extra check g

/-- Raw relation over actual Concrete operations and parser input. It
does not refer to typed binders, erasure, projections or derivations. -/
inductive Target (cfg : Input) (extra check : Bool) : Goal T → Prop where
  | infer : Link (model cfg) b g xs → (b = true → extra = true) →
    (check = true → allowed cfg g = true) →
    (∀ x ∈ xs, Target cfg extra check x) → Target cfg extra check g

variable {cfg : Input} {extra check : Bool} {db : Table cfg} {g : Judgment}

theorem typed_defined {j : Judgment} (h : allowed cfg (erase j) = true) : defined j = true := by
  cases j <;> simp only [erase,allowed,defined,Bool.and_eq_true] at * <;>
    first | exact h | exact h.1

theorem Tracked.typed (u : Tracked db extra check g) : Typed.Derives cfg g := by
  induction u with
  | infer r _ _ _ ih => exact .infer (db.projects r).1 ih

theorem Tracked.checked (u : Tracked db extra true g) : Typed.Checked cfg g := by
  induction u with
  | infer r _ ok _ ih => exact .infer (typed_defined (ok rfl)) (db.projects r).1 ih

theorem Tracked.target (u : Tracked db extra check g) : Target cfg extra check (erase g) := by
  induction u with
  | infer r permit ok _ ih =>
    refine .infer (db.projects r).2 permit ok ?_
    intro child member
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp member
    exact ih x hx

theorem Link.onlyOld {b : Bool} {q xs} (r : Link (model cfg) b q xs)
    (permit : b = true → false = true) : JSCert.Applies (model cfg) q xs := by
  cases r with
  | legacy p => exact p
  | explicit _ => exact Bool.noConfusion (permit rfl)

theorem Target.legacy {q} (u : Target cfg false check q) : JSCert.Derives (model cfg) q := by
  induction u with
  | infer r permit _ _ ih => exact .infer (r.onlyOld permit) ih

theorem Target.legacyChecked {q} (u : Target cfg false true q) : Concrete.Checked cfg q := by
  induction u with
  | infer r permit ok _ ih => exact .infer (ok rfl) (r.onlyOld permit) ih

theorem target_legacy {q} : Target cfg false false q ↔ JSCert.Derives (model cfg) q := by
  refine ⟨Target.legacy,fun u => ?_⟩
  refine JSCert.least (P := Target cfg false false) ?_ u
  intro j xs r ih
  exact .infer (.legacy r) (fun h => h) (by simp) ih

theorem target_checked {q} : Target cfg false true q ↔ Concrete.Checked cfg q := by
  refine ⟨Target.legacyChecked,fun u => ?_⟩
  induction u with
  | infer ok r _ ih => exact .infer (.legacy r) (fun h => h) (fun _ => ok) ih

theorem Tracked.legacy (u : Tracked db false check g) : JSCert.Derives (model cfg) (erase g) :=
  u.target.legacy

theorem Tracked.legacyChecked (u : Tracked db false true g) : Concrete.Checked cfg (erase g) :=
  u.target.legacyChecked

/-- A domain can be certified by a local rule closure argument. This
asks for admissible bindings and child membership at each applicable
typed rule. It does not assume the raw conclusion or child derivations. -/
def Admissible (db : Table cfg) (extra check : Bool) (P : Judgment → Prop) : Prop :=
  ∀ {j xs}, P j → Typed.Applies cfg j xs → (∀ x ∈ xs, Typed.Derives cfg x) →
    (∃ b, db.use b j xs ∧ (b = true → extra = true)) ∧
    (check = true → allowed cfg (erase j) = true) ∧ (∀ x ∈ xs, P x)

theorem Admissible.track {P} (cert : Admissible db extra check P)
    (u : Typed.Derives cfg g) (entry : P g) : Tracked db extra check g := by
  induction u with
  | infer r kids ih =>
    obtain ⟨⟨b,step,permit⟩,ok,sub⟩ := cert entry r kids
    exact .infer step permit ok (fun x hx => ih x hx (sub x hx))

theorem Admissible.forward {P} (cert : Admissible db false check P)
    (u : Typed.Derives cfg g) (entry : P g) : JSCert.Derives (model cfg) (erase g) :=
  (cert.track u entry).legacy

theorem Admissible.forwardChecked {P} (cert : Admissible db false true P)
    (u : Typed.Checked cfg g) (entry : P g) : Concrete.Checked cfg (erase g) :=
  (cert.track u.forget entry).legacyChecked

theorem Admissible.forwardWithSupplement {P} (cert : Admissible db true check P)
    (u : Typed.Derives cfg g) (entry : P g) : Target cfg true check (erase g) :=
  (cert.track u entry).target

end JsProof.JSCert.Erasure

#print axioms JsProof.JSCert.Erasure.typed_defined
#print axioms JsProof.JSCert.Erasure.Tracked.typed
#print axioms JsProof.JSCert.Erasure.Tracked.checked
#print axioms JsProof.JSCert.Erasure.Tracked.target
#print axioms JsProof.JSCert.Erasure.Link.onlyOld
#print axioms JsProof.JSCert.Erasure.Target.legacy
#print axioms JsProof.JSCert.Erasure.Target.legacyChecked
#print axioms JsProof.JSCert.Erasure.target_legacy
#print axioms JsProof.JSCert.Erasure.target_checked
#print axioms JsProof.JSCert.Erasure.Tracked.legacy
#print axioms JsProof.JSCert.Erasure.Tracked.legacyChecked
#print axioms JsProof.JSCert.Erasure.Admissible.track
#print axioms JsProof.JSCert.Erasure.Admissible.forward
#print axioms JsProof.JSCert.Erasure.Admissible.forwardChecked
#print axioms JsProof.JSCert.Erasure.Admissible.forwardWithSupplement
