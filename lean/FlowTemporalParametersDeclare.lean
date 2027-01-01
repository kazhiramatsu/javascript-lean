import FlowTemporalParametersBindings

/-!
Inverting the primitive declare operations rules out duplicated keys and
shows all names were vacant. Use determinism to recover the complete
pending declaration environment, then discharge each initializer from
the head of the pending list. No table of precomputed bindings is passed
to the executable plans.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalParametersComposition
open Objects Objects.Temporal TemporalParameters
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalHelpers (Helper)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalNewRequired (Home)
open TemporalRelations (Pending)
open TopLevel (Goal Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S A B : Type} {sys : Machine S} {w u t : World S} {e b c : Env} {s : Seed}
  {g : Goal} {h : Helper} {r : Realm} {err : TypeErrorInfo} {strict : Bool}
  {v : Payload} {i j : ObjectId} {x : Row} {k : Key} {ks : List Key} {a : V} {vs : List V}
  {xs ys : List Row} {p : TemporalParameters.Program} {global : Object} {terms : Terms}


open TemporalDay (found unique vacant)

theorem declared_cell {writable : Bool}
    (ok : e.declare g k (TemporalRelations.kind writable) = some b) :
    found e k = none ∧ b = e.push k ⟨none,writable⟩ := by
  unfold Env.declare at ok
  unfold found
  cases prior : TopLevel.find k e.locals with
  | some c => rw [prior] at ok; cases ok
  | none =>
    rw [prior] at ok
    cases g <;> cases writable <;> cases ok <;> exact ⟨rfl,rfl⟩

theorem fresh {writable : Bool} (ok : TemporalRelations.Declare g writable e ks b) :
    unique ks = true ∧ vacant e ks := by
  induction ok with
  | done => exact ⟨rfl,fun _ h => nomatch h⟩
  | @more u ks b e k first _ ih =>
    obtain ⟨missing,rfl⟩ := declared_cell first
    have sep : k ∉ ks := by
      intro mem
      have absent := ih.2 k mem
      unfold found Env.push at absent
      rw [TopLevel.find_head] at absent
      cases absent
    refine ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true sep,ih.1⟩,?_⟩
    intro j mem
    cases mem with
    | head => exact missing
    | tail _ inside =>
      have ne : k ≠ j := fun eq => sep (eq.symm ▸ inside)
      exact (TopLevel.find_other _ ne _).symm.trans (ih.2 j inside)

theorem declare_equal {writable : Bool} (a : TemporalRelations.Declare g writable e ks b)
    (d : TemporalRelations.Declare g writable e ks c) : b = c := by
  induction a generalizing c with
  | done => cases d; rfl
  | more first _ ih =>
    cases d with
    | more other tail =>
      cases Option.some.inj (first.symm.trans other)
      exact ih tail

theorem pending {writable : Bool} (ok : TemporalRelations.Declare g writable e ks b) :
    Pending writable b ks ∧ TemporalDay.stays e b := by
  obtain ⟨diff,vac⟩ := fresh ok
  obtain ⟨c,expected,cell,prior,_⟩ := TemporalRelations.declare g writable diff vac
  cases declare_equal expected ok
  exact ⟨cell,prior⟩

theorem initialized (pre : Pending false e (k::ks)) (ok : Init g e k a b) :
    Pending false b ks := by
  obtain ⟨c,other,remain⟩ := start g pre a
  have same := Option.some.inj (other.write.symm.trans ok.write)
  exact same ▸ remain

end JsProof.Test262.TemporalParametersComposition
