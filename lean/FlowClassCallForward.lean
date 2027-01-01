import FlowClassCallReflect

/-! The Reflect argument list is distinct from the values passed in
    the super call. The captured list, forwarded new target, and the
    receiver observed by the parent are checked in the post-call heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperCalls.CallFlow
open Objects (ObjectId)
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open SuperErrors (Expected)
open SuperMethod.MethodFlow (Code noCalls no_calls layout make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Objects

def capture (f : Forward) : Code Entry :=
  generate.bind fun target =>
    save "expectedNewTarget" target <|
      derivedEntry (.given f.passed.values) .capture (some SuperErrors.initial.nodes.length)

theorem capture_effect (f) :
    effect (capture f) SuperErrors.initial = some (f.base,f.base.heap) := rfl

def verify (f : Forward) (self : ObjectId) : Code Unit :=
  .read fun w =>
  insist (decide (ObjectBox.lookup w "thisValue" = some (.object self))) <|
    fetch (ObjectBox.lookup w "args") fun
      | .object arg =>
        insist (decide (ObjectBox.read w arg Assign.lengthKey = some (num f.length))) <|
        insist (decide (ObjectBox.read w arg (Assign.indexKey 0) = some (num f.entries.a))) <|
        insist (decide (ObjectBox.read w arg (Assign.indexKey 1) = some (num f.entries.b))) <|
        insist (decide (ObjectBox.read w arg (Assign.indexKey 2) = some (num f.entries.c))) <|
        fetch (ObjectBox.lookup w "expectedNewTarget") fun expected =>
        insist (decide (ObjectBox.lookup w "actualNewTarget" = some expected)) (.done ())
      | _ => .blocked "arguments object missing"

theorem verify_effect (f self w) :
    effect (verify f self) w = (f.verify w self).map fun t => ((),t) := by
  rw [verify,effect,Forward.verify]
  cases decide (ObjectBox.lookup w "thisValue" = some (.object self))
  · rfl
  cases ObjectBox.lookup w "args" with
  | none => rfl
  | some v =>
    cases v with
    | object arg =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some,guard,ite_true]
      cases decide (ObjectBox.read w arg Assign.lengthKey = some (num f.length))
      · rfl
      cases decide (ObjectBox.read w arg (Assign.indexKey 0) = some (num f.entries.a))
      · rfl
      cases decide (ObjectBox.read w arg (Assign.indexKey 1) = some (num f.entries.b))
      · rfl
      cases decide (ObjectBox.read w arg (Assign.indexKey 2) = some (num f.entries.c))
      · rfl
      cases ObjectBox.lookup w "expectedNewTarget" with
      | none => rfl
      | some target =>
        dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
        cases decide (ObjectBox.lookup w "actualNewTarget" = some target) <;> rfl
    | _ => rfl

def forward (f : Forward) : Code Unit :=
  (capture f).bind fun e =>
  (forwardArray f.outer.values).bind fun _ =>
  (call e.plan).bind (verify f)

theorem forward_effect (f) :
    effect (forward f) SuperErrors.initial = f.test.map (fun t => ((),t)) := by
  rw [forward,sequence,capture_effect,Forward.test]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,forward_array]
  cases reflect f.base.heap f.outer.values with
  | none => rfl
  | some t =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
    rw [sequence]
    have call_eq : effect (call f.base.plan) t = Entry.run {f.base with heap := t} :=
      call_effect {f.base with heap := t}
    rw [call_eq]
    cases Entry.run {f.base with heap := t} with
    | none => rfl
    | some pair =>
      rcases pair with ⟨self,w⟩
      exact verify_effect f self w

end JsProof.Test262.SuperCalls.CallFlow
