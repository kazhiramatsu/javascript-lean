import Test262SmStrictArrayShell

/-!
Nonempty strict-shell scripts run strict first, preserve earlier exception identities and append exactly one fresh error object per successful raisesException predicate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictBehavior
open SmStrictSyntax (Store Ready initial ready)

inductive Steps (verified : Request → Prop) : List Row → Store → Store → Prop where
  | nil : Steps verified [] h h
  | step : Pair verified r h u → Ready u → Steps verified rs u t → Steps verified (r::rs) h t

theorem all_iff {probe : Probe} {verified} (correct : ∀ q, probe q = some true ↔ verified q)
    (rs : List Row) (ok : Ready h) :
    rs.all (matchesBoth probe) = true ↔ ∃ t, Steps verified rs h t ∧ Ready t := by
  induction rs generalizing h with
  | nil => exact ⟨fun _ => ⟨h,.nil,ok⟩,fun _ => rfl⟩
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true_iff,pair_iff correct r ok]
    constructor
    · rintro ⟨⟨u,p,next⟩,rest⟩
      obtain ⟨t,tail,done⟩ := (ih next).mp rest
      exact ⟨t,.step p next tail,done⟩
    · rintro ⟨t,run,done⟩
      cases run with
      | step p next tail => exact ⟨⟨_,p,next⟩,(ih next).mpr ⟨t,tail,done⟩⟩

def checkAll (probe : Probe) : List Row → Bool
  | [] => false
  | r::rs => (r::rs).all (matchesBoth probe)

def Verified (verified : Request → Prop) (rs : List Row) :=
  rs ≠ [] ∧ ∃ t, Steps verified rs initial t ∧ Ready t

theorem verified_iff {probe : Probe} {verified} (correct : ∀ q, probe q = some true ↔ verified q)
    (rs : List Row) : checkAll probe rs = true ↔ Verified verified rs := by
  cases rs with
  | nil => exact ⟨fun hit => (by cases hit),fun no => False.elim (no.1 rfl)⟩
  | cons r rs =>
    exact ⟨fun hit => ⟨(by intro h;cases h),(all_iff correct _ ready).mp hit⟩,
      fun run => (all_iff correct _ ready).mpr run.2⟩

theorem Steps.each (run : Steps verified rs h t) (mem : r ∈ rs) :
    verified r.tight ∧ verified r.loose := by
  induction run with
  | nil => cases mem
  | step p _ _ ih =>
    cases mem with
    | head => exact ⟨p.first,p.second⟩
    | tail _ seen => exact ih seen

def count : List Row → Nat
  | [] => 0
  | r::rs => (if r.strict.failed then 1 else 0) +
    (if r.lenient.failed then 1 else 0) + count rs

theorem Steps.observes (run : Steps verified rs h t) :
    t.nodes.length = h.nodes.length + count rs ∧
      ∀ i o, h.node i = some o → t.node i = some o := by
  induction run with
  | nil => exact ⟨rfl,fun _ _ ok => ok⟩
  | step p _ _ ih =>
    obtain ⟨u,a,b⟩ := p.effects
    obtain ⟨left,keep⟩ := preserved a
    obtain ⟨right,other⟩ := preserved b
    exact ⟨by rw [count,ih.1,right,left,Nat.add_assoc,Nat.add_assoc,Nat.add_assoc],
      fun i o ok => ih.2 i o (other i o (keep i o ok))⟩

end JsProof.Test262.SmStrictBehavior
