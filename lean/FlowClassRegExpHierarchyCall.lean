import FlowClassRegExpHierarchyTag

/-! The operand RegExp.prototype is evaluated after the method lookup
    and before invocation. The unbranded exec failure happens before any
    argument coercion, independently of the supplied matcher operations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpHierarchy.HierarchyFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World getter)
open StringScripts.StringFlow (Code fire fires)
open RegExpMatch.AccessFlow (checked check_effect path_effect resolves assign assign_effect assigned)
open RegExpKind (Family)
open StringFlags (prototype)
open RegExpContext.ContextFlow (Plan heapCell)
open StringFlags (Realm)
open RegExpModifier.ModifierFlow (createPlan create_iff)
open RegExpKind.KindFlow (inspectPlan inspect_iff trace_iff)

def instancePlan (f : Family) (b : Bool) : Code Unit :=
  (RegExpMatch.AccessFlow.path (RegExpKind.prototypePath f)).bind fun _ =>
  (RegExpMatch.AccessFlow.path (path .regexp)).bind fun _ =>
  (expectTrue (origin.caps.callable RegExpKind.isProtoFn)).bind fun _ =>
  (Flow.PrototypeGraph.inherited RegExpKind.boxing (.object f.origin) (.object origin.id)).bind fun
  | .normal hit => expectTrue (decide (hit = b))
  | _ => .blocked "prototype test threw"

theorem instance_iff {f b t} : Runs machine (instancePlan f b) initial.heap () t ↔
    RegExpKind.Observed origin (.isPrototypeOf f b) ∧ t = initial.heap := by
  refine Iff.trans ?_ (RegExpKind.KindFlow.proto_iff (r := origin) (x := f) (b := b))
  rw [instancePlan,Runs.bind_iff,
    RegExpKind.KindFlow.protoTest,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,look,next⟩
    obtain ⟨_,_,access,last⟩ := Runs.bind_iff.mp next
    obtain ⟨_,rfl⟩ := (path_effect ..).run.mp access
    exact ⟨_,_,look,last⟩
  rintro ⟨_,_,look,last⟩
  obtain ⟨_,rfl⟩ := (path_effect ..).run.mp look
  exact ⟨_,_,look,.bind ((path_effect ..).run.mpr ⟨resolves.mpr installed.root,rfl⟩) last⟩

def execPath := Family.typeError.global :: (path .regexp ++ [execRef])

def execGuard (r : Realm) : Code (Objects.Completion Unit) :=
  match StringFlags.original r.scope prototype with
  | none => .done .typeError
  | some _ => .blocked "not the unbranded case"

def failure (s : Values.Text) : Code Unit :=
  (RegExpMatch.AccessFlow.path execPath).bind fun _ =>
    (expectTrue (Strings.allowed s)).bind fun _ =>
      (execGuard initial).bind fun
      | .typeError => .done ()
      | _ => .blocked "expected a brand error"

theorem failure_iff {s} : (∃ t, Runs machine (failure s) initial.heap () t) ↔
    Verified (.exec s) := by
  constructor
  · rintro ⟨_,ran⟩
    obtain ⟨_,_,_,next⟩ := Runs.bind_iff.mp ran
    obtain ⟨_,_,valid,_⟩ := Runs.bind_iff.mp next
    refine .failed installed (Strings.allowed_iff.mp ((Confirms.test ..).run.mp valid).1) ?_
    intro ops slots eq
    rw [installed.absent] at eq
    cases slot : slots prototype with
    | none => exact missing ops slots slot _
    | some => rw [slot] at eq; cases eq
  intro ok
  cases ok with | failed _ valid =>
  have installedPath : RegExpMatch.Resolved initial.heap execPath := RegExpMatch.resolved rfl
  have fail : Runs machine (execGuard initial) initial.heap .typeError initial.heap := by
    rw [execGuard,installed.absent]
    exact .done
  exact ⟨_,.bind ((path_effect ..).run.mpr ⟨resolves.mpr installedPath,rfl⟩)
    (.bind ((Confirms.test ..).run.mpr ⟨Strings.allowed_iff.mpr valid,rfl⟩) (.bind fail .done))⟩

end JsProof.Test262.RegExpHierarchy.HierarchyFlow
