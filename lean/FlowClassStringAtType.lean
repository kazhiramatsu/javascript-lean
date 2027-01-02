import FlowClassStringAtValid

/-! The initial typeof assertion checks String, its prototype and the at method before the receiver text is installed. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringAtPrimitive.AtFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms insist insisting)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V fire fires)
open StringFunctionText (start fn heap)
open StringCalls.LoopFlow (fixed obtainMethod obtained)
open CallableNumeric (Marked)

open PrimitiveHome (key)

def root (i : ObjectId) (k : Key) (target : ObjectId) : Code Unit :=
  (Flow.OrdinaryAccess.get fire i k (.object i) 1).bind fun v =>
    expectTrue (decide (v = .normal (.object target)))

theorem read_root {h t i k target}
    (read : Get getter h i k (.object i) 1 (.normal (.object target),t)) :
    Runs machine (root i k target) h () t :=
  .bind ((Flow.OrdinaryAccess.get_iff fires ..).mpr (Objects.get_iff.mp read))
    ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)

def reference : Code Unit :=
  (root 36 (key "String") 35).bind fun _ =>
  (root 35 (key "prototype") 13).bind fun _ => obtainMethod method (.object 13)

theorem resolved : Runs machine reference start () start :=
  .bind (read_root available.global) (.bind (read_root available.proto) (obtained.mpr available.member))

def enter (p : Program) : Code Unit :=
  reference.bind fun _ => insist (decide (p.kind = typeofMethod)) (expectTrue (Strings.allowed p.input))

theorem enter_iff {p t} :
    Runs machine (enter p) start () t ↔
      (decide (p.kind = typeofMethod) && Strings.allowed p.input) = true ∧ start = t := by
  rw [enter,Runs.bind_iff,Bool.and_eq_true]
  constructor
  · rintro ⟨_,_,read,last⟩
    cases (fixed resolved read).2
    obtain ⟨tag,checked⟩ := insisting.mp last
    obtain ⟨valid,same⟩ := (Confirms.test ..).run.mp checked
    exact ⟨⟨tag,valid⟩,same.symm⟩
  rintro ⟨⟨tag,valid⟩,rfl⟩
  exact ⟨_,_,resolved,insisting.mpr ⟨tag,(Confirms.test ..).run.mpr ⟨valid,rfl⟩⟩⟩

end JsProof.Test262.StringAtPrimitive.AtFlow
