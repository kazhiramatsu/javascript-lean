import FlowClassParamBody

/-! Post-call checks see only globals. Function length stops at the
    first default even when more plain parameters follow. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.Defaults.ParameterFlow
open Flow.Linear (effect sequence fetch insist emit machine)
open Flow.Linear.Query (Reads)
open Flow (Runs)

def count : List Formal → Code Nat
  | [] => .done 0
  | ⟨_,some _⟩ :: _ => .done 0
  | ⟨_,none⟩ :: ps => (count ps).bind fun n => .done (n+1)

theorem counted (ps e) : Reads e (count ps) (some (arity ps)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨name,init⟩
    cases init with
    | some => rfl
    | none => exact ih.map (k := Nat.succ)

def observe (p : Program) : Post → Code Event
  | .check a => (compare a).bind fun v => .done (.same v)
  | .arity expected => (count p.params).bind fun n =>
    insist (decide (n = expected)) (.done (.same (Item.num expected).view))

theorem observe_effect (p gs x) : Reads (outer gs) (observe p x) (checkPost p gs x) := by
  cases x with
  | check a => exact (compare_effect a (outer gs)).map (k := Event.same)
  | arity n =>
    rw [observe,checkPost,Reads,sequence]
    have known := counted p.params (outer gs)
    unfold Reads at known
    rw [known]
    by_cases eq : arity p.params = n
    · rw [ite_eq_left eq]
      change effect (insist (decide (arity p.params = n)) _) (outer gs) = _
      rw [decide_eq_true eq]
      rfl
    rw [ite_eq_right eq]
    change effect (insist (decide (arity p.params = n)) _) (outer gs) = _
    rw [decide_eq_false eq]
    rfl

def posts (p : Program) := Flow.Events.compile (observe p)

theorem posts_effect (p gs xs) : Reads (outer gs) (posts p xs) (checkAll p gs xs) := by
  exact Flow.Linear.Query.read_all (observe_effect p gs) rfl (fun x rest => by rw [checkAll]) xs

theorem verified_back {p gs x v} (ok : Verified p gs x v) :
    checkPost p gs x = some v := by
  cases ok with
  | check h => rw [checkPost,holds_iff.mpr h]; rfl
  | length n => rw [checkPost,ite_eq_left n]

theorem checked_iff {p gs xs es t} :
    Runs machine (posts p xs) (outer gs) es t ↔ Checked p gs xs es ∧ outer gs = t := by
  rw [Flow.Linear.returning (posts_effect ..)]
  constructor
  · exact fun h => ⟨verified_all h.1,h.2⟩
  · rintro ⟨ok,rfl⟩
    refine ⟨?_,rfl⟩
    induction ok with
    | nil => rfl
    | cons first _ ih => rw [checkAll,verified_back first,ih]; rfl

end JsProof.Test262.Defaults.ParameterFlow
