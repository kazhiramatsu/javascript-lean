import Test262ObjectLineageErrors

/-!
For a materialized dense argument list, separate rejection of the target
or replacement by IsConstructor from the exception in the body of Symbol
or BigInt. A missing model branch cannot discharge a throws assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLineage
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
variable {h t : World} {other i : ObjectId} {args : List V}

theorem object_no_error (bad : objectConstruction h i args = some (.typeError,t)) : False := by
  rw [objectConstruction] at bad
  dsimp only at bad
  split at bad
  · obtain ⟨mode,selected,bad⟩ := unpack bad
    cases selected
    obtain ⟨trace,ran,bad⟩ := unpack bad
    let x := args.head?.getD Objects.Value.undef
    change Boxing.run realm h .construct x = _ at ran
    cases fresh : Boxing.fresh realm .construct x with
    | some p =>
      rw [Boxing.run,fresh] at ran
      cases ran
      cases bad
    | none =>
      have same : Boxing.run realm h .valueOf x = some trace := by
        rw [Boxing.run,fresh] at ran
        exact ran
      rcases Lineage.coercion_cases realm h x with ⟨nullish,_⟩ | unsupported | ⟨j,u,hit,_⟩
      · have impossible : ∀ z, Lineage.Nullish z → Boxing.fresh realm .construct z ≠ none := by
          rintro z (rfl|rfl) eq <;> cases eq
        exact impossible x nullish fresh
      · rw [Lineage.coerce,same] at unsupported
        cases unsupported
      · rw [Lineage.coerce,same] at hit
        have eq : trace.result = .normal j := congrArg Prod.fst (Option.some.inj hit)
        have invalid : trace.result.map Objects.Value.object = .typeError :=
          congrArg Prod.fst (Option.some.inj bad)
        rw [eq] at invalid
        cases invalid
  · obtain ⟨mode,selected,bad⟩ := unpack bad
    cases branch : prototypeFor h i Brand.ordinary.prototype <;> rw [branch] at selected <;> cases selected
    obtain ⟨trace,ran,bad⟩ := unpack bad
    cases ran
    cases bad

theorem native_no_error (bad : native h i args = some (.typeError,t)) : False := by
  cases args with
  | nil =>
    unfold native at bad
    obtain ⟨_,_,bad⟩ := unpack bad
    obtain ⟨w,_,bad⟩ := unpack bad
    cases w <;> cases bad
  | cons v xs =>
    cases xs with
    | cons x xs =>
      unfold native at bad
      dsimp only at bad
      obtain ⟨_,_,bad⟩ := unpack bad
      obtain ⟨w,_,bad⟩ := unpack bad
      cases w <;> cases bad
    | nil =>
      unfold native at bad
      dsimp only at bad
      cases guard : sameBrand v i with
      | true =>
        rw [guard,ite_eq_left (rfl : true = true)] at bad
        obtain ⟨_,converted,bad⟩ := unpack bad
        rcases Lineage.coercion_cases realm h v with ⟨nullish,_⟩ | unsupported | ⟨j,u,hit,_⟩
        · rcases nullish with rfl | rfl <;> cases guard
        · rw [unsupported] at converted; cases converted
        · rw [hit] at converted; cases converted; cases bad
      | false =>
        have no : false ≠ true := by intro eq; cases eq
        rw [guard,ite_eq_right no] at bad
        obtain ⟨_,_,bad⟩ := unpack bad
        obtain ⟨w,_,bad⟩ := unpack bad
        cases w <;> cases bad

inductive Failure (h : World) (target : V) (other : Option V) : Prop where
  | targetRejected : constructible h target = false → Failure h target other
  | newTargetRejected : constructible h target = true →
      constructible h (other.getD target) = false → Failure h target other
  | builtinRejected : constructible h target = true →
      constructible h (other.getD target) = true → rejectsConstruction target = true →
      Failure h target other

theorem construct_error {target replacement}
    (bad : construct h target replacement args = some (.typeError,t)) :
    Failure h target replacement ∧ t = h := by
  unfold construct at bad
  dsimp only at bad
  cases valid : constructible h target with
  | false =>
    rw [valid] at bad
    cases bad
    exact ⟨.targetRejected valid,rfl⟩
  | true =>
    cases validOther : constructible h (replacement.getD target) with
    | false =>
      rw [valid,validOther] at bad
      cases bad
      exact ⟨.newTargetRejected valid validOther,rfl⟩
    | true =>
      rw [valid,validOther] at bad
      have skip : (!true) ≠ true := by intro eq; cases eq
      rw [ite_eq_right skip,ite_eq_right skip] at bad
      by_cases rejected : rejectsConstruction target = true
      · rw [ite_eq_left rejected] at bad
        cases bad
        exact ⟨.builtinRejected valid validOther rejected,rfl⟩
      rw [ite_eq_right rejected] at bad
      exfalso
      generalize replacement.getD target = actual at bad
      cases target with
      | primitive _ | symbol _ => cases bad
      | object id =>
        cases actual with
        | primitive _ | symbol _ => cases bad
        | object supplied =>
          dsimp only at bad
          by_cases direct : (id == Brand.ordinary.ctor) = true
          · rw [ite_eq_left direct] at bad
            exact object_no_error bad
          rw [ite_eq_right direct] at bad
          cases body : function h id with
          | none =>
            rw [body] at bad
            obtain ⟨_,_,bad⟩ := unpack bad
            exact native_no_error bad
          | some kind =>
            rw [body] at bad
            cases kind with
            | subclass =>
              obtain ⟨_,_,bad⟩ := unpack bad
              obtain ⟨_,_,bad⟩ := unpack bad
              exact object_no_error bad
            | ordinary =>
              obtain ⟨_,_,_,_,_,_,_,_,_,eq⟩ := body_runs bad
              cases eq
            | _ => cases bad

theorem construct_error_iff {target replacement} :
    construct h target replacement args = some (.typeError,t) ↔
      Failure h target replacement ∧ t = h := by
  refine ⟨construct_error,?_⟩
  rintro ⟨failure,eq⟩
  subst t
  cases failure with
  | targetRejected bad => exact bad_target args _ bad
  | newTargetRejected valid bad =>
    unfold construct
    dsimp only
    rw [valid,bad];rfl
  | builtinRejected valid validOther bad =>
    unfold construct
    dsimp only
    rw [valid,validOther,bad]; rfl

theorem constructible_rejectors (h : World) :
    constructible h (.object Brand.symbol.ctor) = true ∧
    constructible h (.object Brand.bigint.ctor) = true ∧
    rejectsConstruction (.object Brand.symbol.ctor) = true ∧
    rejectsConstruction (.object Brand.bigint.ctor) = true := ⟨rfl,rfl,rfl,rfl⟩

theorem Step.reflected_error {target operands replacement}
    (caught : Step h (.throws (.invoke (.reflect replacement) target operands)) t) :
    ∃ fn u xs s value final, operand h target = some (fn,u) ∧ arguments u operands = some (xs,s) ∧
      overrideValue s replacement = some (value,final) ∧
      Failure final fn value ∧
      t = record (record final (.reflected fn value .typeError)) .caught := by
  obtain ⟨_,_,⟨fn,u,xs,s,left,right,actual⟩,rfl⟩ := caught
  rw [invoke] at actual
  obtain ⟨⟨value,final⟩,given,actual⟩ := unpack actual
  obtain ⟨⟨result,after⟩,ran,actual⟩ := unpack actual
  cases actual
  obtain ⟨cause,rfl⟩ := construct_error ran
  exact ⟨fn,u,xs,s,value,_,left,right,given,cause,rfl⟩
end JsProof.Test262.ObjectLineage
