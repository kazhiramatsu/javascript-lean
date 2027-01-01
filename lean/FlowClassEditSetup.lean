import FlowClassEditExpression

/-! Set up borrowed methods and locked or frozen receivers before
    invoking an editing method. Each write starts after the last read. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EditScripts.EditFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open SearchEffects

def onNamed (id : String) (next : ObjectId → Code Unit) : Code Unit :=
  .read fun h => fetch (SearchEffects.lookup h id) fun
  | .object i => next i
  | _ => .blocked "non-object binding"

theorem onNamed_effect {id : String} {next : ObjectId → Code Unit} {h : Realm}
    {k : V → Option Realm}
    (ok : ∀ i, effect (next i) h = (k (.object i)).map receipt)
    (prim : ∀ d, k (.primitive d) = none)
    (sym : ∀ i, k (.symbol i) = none) :
    effect (onNamed id next) h = (SearchEffects.lookup h id >>= k).map receipt := by
  rw [onNamed,effect]
  apply found
  intro v
  cases v with
  | object i => exact ok i
  | primitive => rw [prim]; rfl
  | symbol => rw [sym]; rfl

def copyMethod (i owner : ObjectId) (source destination : Key) (fn : ObjectId) : Code Unit :=
  (HookFlow.load owner source).bind fun
  | .normal (.object actual) => insist (decide (actual = fn)) <|
      HookFlow.update i destination (.object actual)
  | _ => .blocked "invalid method source"

theorem copy_effect (i owner source destination fn h) :
    effect (copyMethod i owner source destination fn) h =
      (installAt h i owner source destination fn).map receipt := by
  rw [copyMethod,installAt]
  apply Flow.Linear.Gate.value (HookFlow.load_effect owner source h)
  intro result t
  rcases result with (_|actual|_)|_|_ <;> try rfl
  apply given
  intro _
  exact HookFlow.update_effect ..

def borrow (id : String) (owner : ObjectId) (source destination : Key) (fn : ObjectId) : Code Unit :=
  onNamed id fun i => copyMethod i owner source destination fn

theorem borrow_effect (id owner source destination fn h) :
    effect (borrow id owner source destination fn) h =
      (install h id owner source destination fn).map receipt := by
  rw [borrow,install]
  exact onNamed_effect (fun i => copy_effect i owner source destination fn h)
    (fun _ => rfl) (fun _ => rfl)

def lock (i : ObjectId) : Code Unit :=
  .read fun h =>
  insist (ArrayScripts.isArray (project h) i) <|
    fetch (h.node i) fun o => fetch (Arrays.lengthOf o) fun (n,_) =>
      .write (h.setNode i (Arrays.withLength o n false)) (.done ())

theorem lock_effect (i h) : effect (lock i) h = (lockLength h i).map receipt := by
  rw [lock,effect,lockLength]
  apply allow
  intro _
  apply found
  intro _
  apply found
  rintro ⟨_,_⟩
  rfl

def restrict (i : ObjectId) (frozen : Bool) : Code Unit :=
  .read fun h =>
  insist (ArrayScripts.isArray (project h) i || ordinary h i) <|
    fetch (h.node i) fun o =>
      .write (h.setNode i (if frozen then freeze o else {o with extensible := false})) (.done ())

theorem restrict_effect (i flag h) :
    effect (restrict i flag) h = (restrictObject h i flag).map receipt := by
  rw [restrict,effect,restrictObject]
  apply allow
  intro _
  apply found
  intro _
  rfl

end JsProof.Test262.EditScripts.EditFlow
