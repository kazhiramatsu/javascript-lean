import Test262DescriptorRules

/-! Statement execution and its relation agree in both directions.
Successful check and throw assertions constrain the exact observed value
or error as well as the post-state. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000

namespace JsProof.Test262.DescriptorScripts
open Objects Values

variable {strict helper : Bool} {h t : Store} {s : Statement}

theorem deleteTest_iff {obj key : Expr} {expected : Bool} :
    performStep strict helper h (.deleteTest obj key expected) = some t ↔
      StatementRule strict helper h (.deleteTest obj key expected) t := by
  rw [performStep,StatementRule]
  constructor
  · intro ok
    obtain ⟨⟨result,mid⟩,first,last⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal v =>
      cases v with
      | primitive d =>
        cases d with
        | flag flag =>
          obtain ⟨matchFlag,eq⟩ := guard_then.mp last
          change some mid = some t at eq
          have same : flag = expected := eq_of_beq matchFlag
          cases eq
          cases same
          exact first
        | _ => cases last
      | _ => cases last
    | _ => cases last
  · intro ok
    rw [ok]
    cases expected <;> rfl

theorem range_iff {a : Action} {arrow directive : Bool} :
    performStep strict helper h (.invocation true arrow directive a) = some t ↔
      StatementRule strict helper h (.invocation true arrow directive a) t := by
  rw [performStep,StatementRule]
  constructor
  · intro ok
    obtain ⟨⟨result,mid⟩,first,last⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | throwValue v =>
      cases v with
      | object i =>
        obtain ⟨error,eq⟩ := guard_then.mp last
        change some mid = some t at eq
        cases eq
        exact ⟨i,first,error⟩
      | _ => cases last
    | _ => cases last
  · rintro ⟨i,err,member⟩
    exact Assign.bind_some_iff.mpr ⟨_,err,guard_then.mpr ⟨member,rfl⟩⟩

theorem stepRule_iff :
    performStep strict helper h s = some t ↔ StatementRule strict helper h s t := by
  cases s with
  | declare id init =>
    cases init with
    | none => exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some eq.symm⟩
    | some => exact bound_iff
  | assign => exact bound_iff
  | enumerate => rfl
  | same => exact same_iff
  | probe =>
    rw [performStep,StatementRule]
    cases helper
    · exact ⟨fun eq => (by cases eq),fun h => (by cases h.1)⟩
    · exact ⟨fun eq => ⟨rfl,eq⟩,fun h => h.2⟩
  | verify => exact verify_iff
  | act a =>
    rw [performStep,StatementRule]
    constructor
    · intro ok
      obtain ⟨⟨result,mid⟩,first,last⟩ := Assign.bind_some_iff.mp ok
      cases result with
      | normal v => cases last; exact ⟨v,first⟩
      | _ => cases last
    · rintro ⟨v,ok⟩
      rw [ok]
      rfl
  | caught => exact protectedStep_iff
  | deleteTest => exact deleteTest_iff
  | invocation range arrow directive a =>
    cases range
    · rw [performStep,StatementRule]
      constructor
      · intro ok
        obtain ⟨⟨result,mid⟩,first,last⟩ := Assign.bind_some_iff.mp ok
        cases result with
        | typeError => cases last; exact first
        | _ => cases last
      · intro ok
        rw [ok]
        rfl
    · exact range_iff
  | check e =>
    rw [performStep,StatementRule,← checkValue_iff]
    constructor
    · intro ok
      obtain ⟨⟨v,mid⟩,first,last⟩ := Assign.bind_some_iff.mp ok
      cases v with
      | primitive d =>
        cases d with
        | flag b =>
          cases b with
          | true => cases last; exact first
          | false => cases last
        | _ => cases last
      | _ => cases last
    · intro ok
      rw [ok]
      rfl

theorem step_iff : step strict helper h s = some t ↔ Acts strict helper h s t := by
  rw [step,Acts]
  constructor
  · intro ok
    obtain ⟨u,ran,done⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨valid,same⟩ := guard_then.mp done
    change some u = some t at same
    cases same
    exact ⟨stepRule_iff.mp ran,by simpa using valid⟩
  · rintro ⟨rule,clean⟩
    refine Assign.bind_some_iff.mpr ⟨_,stepRule_iff.mpr rule,guard_then.mpr ⟨?_,rfl⟩⟩
    rw [clean]
    rfl

inductive Sequence (strict helper : Bool) : Store → List Statement → Store → Prop where
  | done {start : Store} : Sequence strict helper start [] start
  | next {start mid final : Store} {stmt : Statement} {rest : List Statement} :
      Acts strict helper start stmt mid → Sequence strict helper mid rest final →
      Sequence strict helper start (stmt :: rest) final

theorem run_iff {p : List Statement} :
    run strict helper h p = some t ↔ Sequence strict helper h p t := by
  induction p generalizing h with
  | nil => exact ⟨fun eq => by cases eq; exact .done,fun steps => by cases steps; rfl⟩
  | cons stmt rest ih =>
    rw [run,Option.bind_eq_bind,Assign.bind_some_iff]
    constructor
    · rintro ⟨u,first,tail⟩
      exact .next (step_iff.mp first) (ih.mp tail)
    · intro steps
      cases steps with
      | next head tail => exact ⟨_,step_iff.mpr head,ih.mpr tail⟩

theorem Sequence.deterministic {p : List Statement} {u : Store}
    (left : Sequence strict helper h p t) (right : Sequence strict helper h p u) : t = u :=
  Option.some.inj ((run_iff.mpr left).symm.trans (run_iff.mpr right))

theorem Sequence.valid {p : List Statement} (steps : Sequence strict helper h p t)
    (clean : h.extra.invalid = false) : t.extra.invalid = false := by
  induction steps with
  | done => exact clean
  | next head _ ih => exact ih head.2

end JsProof.Test262.DescriptorScripts
