import Test262TemporalLimitsRead

/-!
A failed parser or an unsupported operation cannot supply a RangeError.
The reason and the point at which it arises are both retained, including
reference-date failure after the conversion succeeded.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalLimits
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Ready Live)

open Values (Text)
open TemporalInvalid (Attempt)
open ISO.Bounds (Stamp Policy Verdict Answer Reason)

variable {s : Site} {b : Option Fixture} {a : Attempt} {v : Stamp} {o : Verdict}
  {x : Text} {success : Bool} {p : Program}

inductive Result (s : Site) (b : Option Fixture) (a : Attempt) (v : Stamp) : Verdict → Prop where
  | early {e} : v.reason = some e → Result s b a v (.range e)
  | computed {out} : v.reason = none → apply s (actual b) v a = some out → Result s b a v out

structure CheckedCall (s : Site) (b : Option Fixture) (x : Text) (success : Bool)
    (a : Attempt) (v : Stamp) (o : Verdict) : Prop where
  supported : allowed s b a = true
  grammar : ∃ m, policy a = some m ∧ ISO.Bounds.Decoded s.family x m v
  result : Result s b a v o
  valid : o.valid = true
  branch : o.success = success

theorem inspect (ok : expect s b x success a = true) :
    ∃ v o, CheckedCall s b x success a v o := by
  unfold expect at ok
  split at ok <;> try cases ok
  next admitted =>
    split at ok <;> try cases ok
    next m mode =>
      split at ok <;> try cases ok
      next v value =>
        have decoded := ISO.Bounds.decoded value
        split at ok
        · next e why =>
          rw [Bool.not_eq_true'] at ok
          exact ⟨_,_,admitted,⟨m,mode,decoded⟩,.early why,rfl,ok.symm⟩
        · next good =>
          split at ok <;> try cases ok
          next answer result =>
            rw [Bool.and_eq_true,decide_eq_true_eq] at ok
            exact ⟨_,_,admitted,⟨m,mode,decoded⟩,.computed good result,ok.1,ok.2⟩

theorem CheckedCall.admitted (h : CheckedCall s b x success a v o) :
    a.admitted s b = true := by
  have ok := h.supported
  unfold allowed at ok
  rw [Bool.and_eq_true] at ok
  exact ok.1

theorem Result.unique {o' : Verdict} (h : Result s b a v o) (k : Result s b a v o') : o = o' := by
  cases h <;> cases k
  · next e p e' q =>
    have same := Option.some.inj (p.symm.trans q)
    rw [same]
  · next p q _ => cases p.symm.trans q
  · next p _ _ q => cases p.symm.trans q
  · next _ p _ q => exact Option.some.inj (p.symm.trans q)

theorem consistent (ok : expect s b x success a = true) (other : expect s b x false a = true) :
    success = false := by
  obtain ⟨v,o,h⟩ := inspect ok
  obtain ⟨v',o',k⟩ := inspect other
  obtain ⟨m,hm,hv⟩ := h.grammar
  obtain ⟨m',km,kv⟩ := k.grammar
  cases Option.some.inj (hm.symm.trans km)
  cases hv.unique kv
  cases h.result.unique k.result
  exact h.branch.symm.trans k.branch

structure Group (s : Site) (b : Option Fixture) (xs : List Text) (ok : Bool)
    (calls : List Attempt) : Prop where
  limit : xs.length ≤ Arrays.maxLength
  nonempty : xs.isEmpty = false
  actions : calls.isEmpty = false
  valid : xs.all (fun x => calls.all (expect s b x ok)) = true

theorem grouped {xs calls} (ok : group s b xs success calls = true) :
    Group s b xs success calls := by
  simp only [group,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

structure Checked (p : Program) : Prop where
  listed : p.site.target.Listed
  goal : p.site.goal.isSome = true
  named : p.site.goal = ISO.target p.site.family
  prepared : TemporalInvalid.prepared p.site p.binding = true
  good : Group p.site p.binding p.valid true p.calls
  bad : Group p.site p.binding p.invalid false p.assertions

theorem checked (ok : check p = true) : Checked p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨listed,goal⟩,name⟩,prep⟩,good⟩,bad⟩ := ok
  exact ⟨TemporalBuiltin.listed listed,goal,name,prep,grouped good,grouped bad⟩

end JsProof.Test262.TemporalLimits
