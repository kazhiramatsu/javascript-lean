import Test262TemporalLunarPairCalculate

/-!
A failed lookup is never a RangeError witness. Reject requires a
diagnosed field conflict. Constrain must find the original calendar's
year length, create a valid instance and read the expected month code.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarPair
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params)
open TemporalLunarDelta (payload allowed bag dateFields numeric present allRead readAll)
open TemporalLunarUpdate (midnight)
open TemporalDistance (Host Live)
open GeneratorMeta (ascii)
open Objects.Intl

variable {p : Params} {o : Overflow} {x : Row} {v a b : DateValue}

def Initial (p : Params) (f : Civil.Fields) (v : DateValue) :=
  let args := f.prepare p.system.eras p.kind
  args.incomplete p.system.eras p.kind = false ∧ Resolved args p.system p.kind v

theorem Calculated.calls (ok : Calculated p x v) :
    ∀ code, Initial p (x.input p.kind code) v := by
  rintro (_|_)
  · exact Civil.created ok.number
  · exact Civil.created ok.code

structure Limit (p : Params) (x : Row) (o : Overflow) (v : DateValue) : Prop where
  negative : Fault.Fails p.system p.kind
    ((outside p.kind x o.reject).prepare p.system.eras p.kind) true .invalid
  positive : 0 < o.constrain
  adjust : ∃ z, p.system.plan x.year = some z ∧
    Initial p (outside p.kind x (min o.constrain z.widths.length)) v
  valid : (payload p.kind v).valid
  code : (v.read p.system p.kind).monthCode = o.expected.text
  reads : TemporalLunarUpdate.Reading p v (payload p.kind v) (TemporalLunarUpdate.read p v)

theorem limit (ok : extraCheck p x o) : ∃ v, Limit p x o v := by
  rw [extraCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  have fault := Fault.classified ok.1
  have result := ok.2
  cases trial : limited p x o.constrain with
  | none => rw [trial] at result; cases result
  | some v =>
    rw [trial] at result
    dsimp only at result
    rw [Bool.and_eq_true,decide_eq_true_eq] at result
    unfold limited at trial
    by_cases h : 0 < o.constrain
    · cases plan : p.system.plan x.year with
      | none => rw [ite_eq_left h,plan] at trial; cases trial
      | some z =>
        have applied : createDate p.system p.kind
            (outside p.kind x (min o.constrain z.widths.length)) = some v := by
          rw [ite_eq_left h,plan] at trial
          exact trial
        exact ⟨v,fault,h,⟨z,plan,created applied⟩,result.1,result.2,
          TemporalLunarUpdate.reads (created applied).2 _ rfl⟩
    · rw [ite_eq_right h] at trial; cases trial

structure Cases (p : Params) (o : Overflow) (x : Row) (a b : DateValue) : Prop where
  literal : TagOrder.ordinary x.fields
  number : TagOrder.ordinary (arguments p (x.input p.kind false))
  code : TagOrder.ordinary (arguments p (x.input p.kind true))
  strict : TagOrder.ordinary (arguments p (outside p.kind x o.reject))
  defaultArgs : TagOrder.ordinary (arguments p (outside p.kind x o.constrain))
  values : Calculated p x a
  bound : Limit p x o b

theorem casesOf {l : Layout} (ok : checkRow l x) :
    ∃ a b, Cases l.params l.excess x a b := by
  rw [checkRow,Bool.and_eq_true,Bool.and_eq_true,room,
    Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨a,values⟩ := calculated ok.1.2
  obtain ⟨b,limit⟩ := limit ok.2
  exact ⟨a,b,ok.1.1.1.1.1.1,ok.1.1.1.1.1.2,ok.1.1.1.1.2,ok.1.1.1.2,ok.1.1.2,values,limit⟩

end JsProof.Test262.TemporalLunarPair
