import Test262ArgumentContextStore

/-! Write down the state after the definition, at function return
and after the property helper. Every external observation uses the
updated store. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentContexts
open Objects DescriptorScripts

open Values

def Executed (strict : Bool) (p : RootCase) (t : Store) : Prop :=
  p.safe strict = true ∧ ∃ base h vs,
    Sequence strict true (initial p.bindings) p.bindings base ∧
    p.mutate base = some h ∧ p.values.mapM scalarValue = some vs ∧
    vs.length ≤ Arrays.maxLength ∧
    Sequence strict true (capture strict p.result vs h) p.observations t

theorem run_iff {strict : Bool} {p : RootCase} {t : Store} :
    p.run strict = some t ↔ Executed strict p t := by
  unfold RootCase.run Executed
  rw [guard_then]
  constructor
  · rintro ⟨safe,ok⟩
    obtain ⟨base,before,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨h,edited,inside⟩ := Assign.bind_some_iff.mp more
    obtain ⟨vs,args,last⟩ := Assign.bind_some_iff.mp inside
    obtain ⟨small,after⟩ := guard_then.mp last
    exact ⟨safe,base,h,vs,DescriptorScripts.run_iff.mp before,edited,args,
      of_decide_eq_true small,DescriptorScripts.run_iff.mp after⟩
  · rintro ⟨safe,base,h,vs,before,edited,args,small,after⟩
    exact ⟨safe,Assign.bind_some_iff.mpr ⟨base,DescriptorScripts.run_iff.mpr before,
      Assign.bind_some_iff.mpr ⟨h,edited,Assign.bind_some_iff.mpr ⟨vs,args,guard_then.mpr
        ⟨decide_eq_true small,DescriptorScripts.run_iff.mpr after⟩⟩⟩⟩⟩

def Completes (strict helper : Bool) : Program → Prop
  | .eval p => SyntaxFailure strict p
  | .shadow p => helper = true ∧ ∃ t, Executed strict p t

theorem accepted {strict helper : Bool} {p : Program} (ok : accepts strict helper p = true) :
    Completes strict helper p := by
  cases p with
  | eval q => exact q.syntax ok
  | shadow q =>
    rw [accepts,Bool.and_eq_true] at ok
    refine ⟨ok.1,?_⟩
    cases eq : q.run strict with
    | none => have yes := ok.2; rw [eq] at yes; cases yes
    | some t => exact ⟨t,run_iff.mp eq⟩

theorem sound {m : Modes} {helper : Bool} {p : Program} (ok : check m helper p = true)
    (strict : Bool) (required : m.includes strict = true) : Completes strict helper p := by
  rw [check,Bool.and_eq_true] at ok
  obtain ⟨sloppy,exactMode⟩ := ok
  apply accepted
  cases strict
  · rw [required] at sloppy
    exact sloppy
  · rw [required] at exactMode
    exact exactMode

end JsProof.Test262.ArgumentContexts
