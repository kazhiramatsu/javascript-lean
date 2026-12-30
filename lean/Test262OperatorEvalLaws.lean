import Test262OperatorEvalRun

/-!
Equivalence for every host policy permitting this inner source. A denied compilation never supplies a successful run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorEval
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open JsProof.Objects.Strings
open StringScripts (World getter proto)
open StringEvalVar (Argument Permission evaluate Input Created)
open StringCreation (realm)
open Assignments (ascii)
open PrimitiveHome (key)

theorem step_iff {allow : Permission} {t u : World} {c : Check}
    (eval : evaluate allow strict a initial = some (.undef,t)) :
    step allow strict initial a c = some u ↔ Observed strict initial a c t ∧ u = t := by
  rw [step,ready]
  dsimp only [Bind.bind, Option.bind]
  rw [eval]
  dsimp only
  rw [(computed t c.method).1]
  dsimp only
  constructor
  · intro good
    obtain ⟨_,same,last⟩ := Assign.bind_some_iff.mp good
    cases last
    have equality := ScopeEval.allowed same
    refine ⟨⟨initial,t,prepared _,(StringEvalVar.input eval).2,?_,equality⟩,rfl⟩
    rw [← equality]
    exact (computed _ _).2
  · rintro ⟨⟨_,_,_,_,_,eq⟩,rfl⟩
    rw [eq]
    simp only [guard,ite_eq_left]
    rfl

theorem binding (allow strict) :
    evaluate allow strict .binding initial = some (.undef,initial) := rfl

theorem discard (allow strict) :
    evaluate allow strict .discard initial = some (.undef,initial) := rfl

theorem execute_iff {allow : Permission} (granted : allow source = true) {strict p w} :
    execute allow strict p = some w ↔ Runs strict p ∧ w = final strict := by
  constructor
  · intro ok
    obtain ⟨_,code,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨h,a,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨t,b,last⟩ := Assign.bind_some_iff.mp rest
    have same := ScopeEval.allowed code
    obtain ⟨x,rfl⟩ := (step_iff (binding ..)).mp a
    obtain ⟨y,rfl⟩ := (step_iff (discard ..)).mp b
    rw [same] at last
    obtain ⟨z,rfl⟩ := (step_iff (direct granted strict)).mp last
    exact ⟨⟨same,x,y,by rw [same]; exact z⟩,rfl⟩
  · rintro ⟨⟨same,x,y,z⟩,rfl⟩
    rw [same] at z
    have a := (step_iff (binding allow strict)).mpr ⟨x,rfl⟩
    have b := (step_iff (discard allow strict)).mpr ⟨y,rfl⟩
    have d := (step_iff (direct granted strict)).mpr ⟨z,rfl⟩
    rw [execute,same]
    change (step allow strict initial .binding p.binding >>= fun h =>
      step allow strict h .discard p.discard >>= fun t =>
        step allow strict t (.script source) p.script) = _
    rw [a]
    change (step allow strict initial .discard p.discard >>= fun t =>
      step allow strict t (.script source) p.script) = _
    rw [b]
    exact d

theorem denied {allow : Permission} (blocked : allow source = false) (strict p) :
    execute allow strict p = none := by
  cases ok : execute allow strict p with
  | none => rfl
  | some w =>
    obtain ⟨_,code,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,_,last⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,_,check⟩ := Assign.bind_some_iff.mp last
    obtain ⟨⟨_,_⟩,operand,_⟩ := Assign.bind_some_iff.mp check
    rw [ScopeEval.allowed code] at operand
    have yes := (StringEvalVar.evaluated operand).1
    cases yes.symm.trans blocked

def approved (p : Program) :=
  (execute enabled false p).isSome && (execute enabled true p).isSome

theorem checked_iff {strict p} : (execute enabled strict p).isSome = true ↔ Runs strict p := by
  constructor
  · cases ok : execute enabled strict p with
    | none => intro h; cases h
    | some w => exact fun _ => ((execute_iff (allow := enabled) rfl).mp ok).1
  · intro run
    rw [(execute_iff (allow := enabled) rfl).mpr ⟨run,rfl⟩]
    rfl

theorem approved_iff {p} : approved p = true ↔ ∀ strict, Runs strict p := by
  rw [approved,Bool.and_eq_true,checked_iff,checked_iff]
  constructor
  · rintro ⟨x,y⟩ strict; cases strict; exact x; exact y
  · exact fun both => ⟨both false,both true⟩

end JsProof.Test262.OperatorEval
