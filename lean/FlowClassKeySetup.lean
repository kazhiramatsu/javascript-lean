import FlowClassKeyFunctions

/-! Allocate the log array or all conversion functions and their
    captured names before class definition. No later observation
    depends on a separately reconstructed setup. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassFieldKeys.KeyFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (World State put)
open SuperMethod.MethodFlow (Code)
open ClassProcess (Site)
open Flow.Linear.Commands (receipt)
open Values (Text)

def fresh (x : String) : Code Unit :=
  (emit ObjectBox.freshSymbol).bind fun v =>
  .read fun h => .write (put h x v) (.done ())

theorem fresh_effect (x h) :
    effect (fresh x) h = some (receipt (symbol h x)) := by rfl

def start (symbols : Bool) : Code Unit :=
  if symbols then
    (fresh "s1").bind fun _ =>
    (fresh "s2").bind fun _ =>
    fresh "s3"
  else .done ()

theorem start_effect (symbols h) :
    effect (start symbols) h = some (receipt
      (if symbols then symbol (symbol (symbol h "s1") "s2") "s3" else h)) := by
  cases symbols <;> rfl

def setup : Setup → Code Unit
  | .log symbols =>
    (ObjectBox.BoxFlow.array []).bind fun arr =>
    .read fun h => .write (put h "x" arr) <|
      if symbols then fresh "y" else .done ()
  | .convert symbols a b c =>
    (start symbols).bind fun _ =>
    (ObjectBox.BoxFlow.function .undef).bind fun err =>
    .read fun h => .write (put h "err" err) <|
    (bindMethods a "obj1").bind fun _ =>
    (bindMethods b "obj2").bind fun _ =>
    bindMethods c "obj3"

theorem setup_effect (s : Setup) :
    effect (setup s) initial = s.run.map receipt := by
  cases s with
  | log symbols =>
    rw [setup,sequence,ObjectBox.BoxFlow.array_effect,Setup.run]
    cases symbols <;> rfl
  | convert symbols a b c =>
    rw [setup,sequence,start_effect,Setup.run]
    let h := if symbols then symbol (symbol (symbol initial "s1") "s2") "s3" else initial
    let pair := ObjectBox.generated h .undef
    dsimp only [Option.bind_eq_bind,Option.bind_some,receipt]
    rw [sequence,ObjectBox.BoxFlow.function_effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
    rw [sequence,methods_effect]
    cases a.bind (put pair.2 "err" pair.1) "obj1" with
    | none => rfl
    | some t =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,receipt]
      rw [sequence,methods_effect]
      cases b.bind t "obj2" with
      | none => rfl
      | some u => exact methods_effect _ _ _

end JsProof.Test262.ClassFieldKeys.KeyFlow
