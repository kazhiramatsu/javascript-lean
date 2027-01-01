import JPreservationBridgeSoloLink

/-!
Compose disjoint or overlapping fragment checks left to right. Only
an unrecognized syntax can fall through. A disagreement remains a
disagreement and retains its evidence in the combined relation.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)

open JsProof.Test262.Completions (Assertion Observation World)
open JsProof.Test262.Completions.Flow (driver)

variable {cfg : Input} {strict : Bool} {prior : Constant} {p : Construct}
    {a : Assertion} {obs : Observation} {w t : World}
    {tests : List Assertion} {events : List Observation} {source : String}


structure Fragment where
  classify : Bool → Assertion → Option Bool
  relates : Input → Bool → Assertion → Observation → Prog → Out → Prop

def Fragment.Sound (f : Fragment) (cfg : Input) :=
  ∀ {strict w a obs t b}, Completions.Step (driver false) strict w a obs t →
    f.classify strict a = some b →
    ∃ file o, f.relates cfg strict a obs file o ∧
      (observe (o.val.atN 1) = scalar a.expected ↔ b = true)

def Fragment.merge (f g : Fragment) : Fragment where
  classify strict a :=
    match f.classify strict a with
    | some b => some b
    | none => g.classify strict a
  relates cfg strict a obs file o :=
    f.relates cfg strict a obs file o ∨
      (f.classify strict a = none ∧ g.relates cfg strict a obs file o)

theorem Fragment.Sound.merge {f g : Fragment} (left : f.Sound cfg) (right : g.Sound cfg) :
    (f.merge g).Sound cfg := by
  intro strict w a obs t b step chosen
  simp only [Fragment.merge] at chosen
  cases first : f.classify strict a with
  | none =>
    rw [first] at chosen
    obtain ⟨file,o,rel,eq⟩ := right step chosen
    exact ⟨file,o,.inr ⟨first,rel⟩,eq⟩
  | some v =>
    rw [first] at chosen
    cases chosen
    obtain ⟨file,o,rel,eq⟩ := left step first
    exact ⟨file,o,.inl rel,eq⟩

def Fragment.Each (f : Fragment) (cfg : Input) (strict : Bool)
    (tests : List Assertion) (events : List Observation) :=
  ∀ (i : Nat) (a : Assertion) (b : Bool), tests[i]? = some a → f.classify strict a = some b →
    ∃ obs file o, events[i]? = some obs ∧ f.relates cfg strict a obs file o ∧
      (observe (o.val.atN 1) = scalar a.expected ↔ b = true)

theorem Fragment.Sound.sequence {f : Fragment} (h : f.Sound cfg)
    (steps : Completions.Sequence (driver false) strict w tests events t) :
    f.Each cfg strict tests events := by
  induction steps with
  | done =>
    intro i _ _ bad
    cases i <;> cases bad
  | more step _ ih =>
    intro i a b found ok
    cases i with
    | zero =>
      cases found
      obtain ⟨file,o,rel,eq⟩ := h step ok
      exact ⟨_,file,o,rfl,rel,eq⟩
    | succ i => exact ih i a b found ok

def Fragment.covered (f : Fragment) (strict : Bool) (tests : List Assertion) :=
  tests.all fun a => (f.classify strict a).isSome

theorem Fragment.Each.all {f : Fragment}
    (h : f.Each cfg strict tests events) (ok : f.covered strict tests = true)
    {i : Nat} (found : tests[i]? = some a) :
    ∃ b obs file o, f.classify strict a = some b ∧ events[i]? = some obs ∧
      f.relates cfg strict a obs file o ∧
      (observe (o.val.atN 1) = scalar a.expected ↔ b = true) := by
  have selected : (f.classify strict a).isSome = true :=
    List.all_eq_true.mp ok a (List.mem_of_getElem? found)
  cases hit : f.classify strict a with
  | none => rw [hit] at selected; cases selected
  | some b =>
    obtain ⟨obs,file,o,atObs,rel,eq⟩ := h i a b found hit
    exact ⟨b,obs,file,o,rfl,atObs,rel,eq⟩

def withPrior : Fragment where
  classify := agreement
  relates cfg strict a obs file o := ∃ prior p, Pairing cfg strict a obs prior p file o

theorem prior_sound (bridge : Projects (Execution.Derives cfg)) : withPrior.Sound cfg := by
  intro strict w a obs t b step chosen
  change agreement strict a = some b at chosen
  unfold agreement at chosen
  cases h : translate strict a.text with
  | none => rw [h] at chosen; cases chosen
  | some pair =>
    rw [h] at chosen
    cases chosen
    obtain ⟨file,o,rel⟩ := step_paired bridge step (translated (prior := pair.1) (p := pair.2) h)
    exact ⟨file,o,⟨_,_,rel⟩,rel.agreement⟩

def standalone : Fragment where
  classify strict a := (soloTranslate strict a.text).map fun _ => true
  relates cfg strict a obs file o := ∃ q, SoloPairing cfg strict a obs q file o

theorem standalone_sound (bridge : Projects (Execution.Derives cfg)) :
    standalone.Sound cfg := by
  intro strict w a obs t b step chosen
  simp only [standalone] at chosen
  cases h : soloTranslate strict a.text with
  | none => rw [h] at chosen; cases chosen
  | some q =>
    rw [h] at chosen
    cases chosen
    obtain ⟨file,o,rel⟩ := solo_paired bridge step (solo_translated h)
    exact ⟨file,o,⟨_,rel⟩,fun _ => rfl,fun _ => rel.agreement⟩

def combined := withPrior.merge standalone
def allAgreement := combined.classify

theorem combined_sound (bridge : Projects (Execution.Derives cfg)) : combined.Sound cfg :=
  Fragment.Sound.merge (prior_sound bridge) (standalone_sound bridge)

theorem FileEvidence.comparisons {f : Fragment} {target : World}
    (h : FileEvidence cfg strict source tests events target) (ok : f.Sound cfg) :
    f.Each cfg strict tests events := ok.sequence h.run

end JsProof.JSCert.Typed.Invariant.Script.Comparison
