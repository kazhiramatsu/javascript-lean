import FlowEvalOtherRealmRoute

/-!
Allocate two caller-side references, publish the other global and
bind its eval value. The starting pair consists of two independently
supplied fresh stores with the same initial contents.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalOtherRealmComposition
open Flow.Linear
open GeneratorMeta (V key ascii num)
open Values (Text)
open EvalCells (Store top root)
open EvalCellsComposition (readValue readValue_iff readValue_eq absent absent_eq
  publish publish_eq declare declare_eq)
open EvalOtherRealm (Realm Realms evalId otherRef otherEvalRef reference fresh initial entry programBody)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique lift_store)
variable {s t u : Store} {w z : Realms} {v : V} {caller : Bool} {code : Text}
  {c : EvalResult.Completion} {callee : Nat} {p : EvalOtherRealm.Program}

def allocate : Code Store (Nat × Nat) := .read fun s =>
  let (i,f) := s.script.functions.fresh .partialObject {}
  let (j,f) := f.fresh .builtIn {}
  .write {s with script := {s.script with functions := f}} (.done (i,j))

def setup : Code Realms Unit :=
  (atRealm .home (declare "other")).bind fun _ =>
  (atRealm .home (declare "otherEval")).bind fun _ =>
  (atRealm .home allocate).bind fun ids =>
  (atRealm .home (publish "other" (.object ids.1))).bind fun _ =>
  (atRealm .home (readValue top root "other")).bind fun
  | .object g => require (reference g = some (.other,AnnexOverwrite.globalId)) <|
    (atRealm .other (readValue top root "eval")).bind fun
    | .object k => require (reference ids.2 = some (.other,k))
        (atRealm .home (publish "otherEval" (.object ids.2)))
    | _ => .blocked "missing imported eval"
  | _ => .blocked "missing remote global"

theorem prepared : Trace setup ⟨fresh,fresh⟩ () initial := by
  rw [Trace,trace_iff]; rfl

theorem setup_iff : Trace setup ⟨fresh,fresh⟩ () z ↔
    EvalOtherRealm.callerFrame = some z.home ∧ z.other = fresh := by
  rw [EvalOtherRealm.launch]
  constructor
  · intro ok
    cases (unique ok prepared).2
    exact ⟨rfl,rfl⟩
  · obtain ⟨home,other⟩ := z
    rintro ⟨same,rest⟩
    cases same; cases rest
    exact prepared

theorem enter_iff {name n} (source : EvalVisibility.inner code = some (programBody name n)) :
    Trace (dispatch otherEvalRef code caller) initial c z ↔
      c = .normal .undef ∧ z.home = entry ∧
      ∃ t v, EvalVisibility.Evaluated .noLeak false false (programBody name n) fresh t z.other v := by
  have read : (EvalVisibility.engine .noLeak).parse code =
      some (.body false (programBody name n)) := GeneratorMeta.repack source rfl
  rw [dispatch,routed (r:=.other) (by rfl),EvalTransfer.body_iff rfl read]
  obtain ⟨home,other⟩ := z
  constructor
  · rintro ⟨⟨result,passed,done⟩,fixed⟩
    obtain ⟨rfl,t,v,steps⟩ := EvalVisibilityComposition.emit_iff.mp passed
    cases fixed
    exact ⟨done.symm,rfl,t,v,steps⟩
  · rintro ⟨rfl,eq,t,v,steps⟩
    change home = entry at eq
    cases eq
    refine ⟨⟨.empty,EvalVisibilityComposition.emit_iff.mpr ⟨rfl,t,v,?_⟩,rfl⟩,rfl⟩
    exact steps

end JsProof.Test262.EvalOtherRealmComposition
