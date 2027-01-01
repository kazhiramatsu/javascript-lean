import FlowClassDefaultBind

/-! Function.prototype.apply materializes the argument list by indexed
    reads, independently of any replacement Array iterator. In this
    fragment the class Call rejection comes after those reads. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassDefault.DefaultFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Flow.Linear (isolate isolate_eq)
open ObjectBox.BoxFlow (load load_effect)

def indexed (array next : Nat) : Nat → Code (List V)
  | 0 => .done []
  | n+1 => (load array (Assign.indexKey next)).bind fun v =>
    (indexed array (next+1) n).bind fun vs => .done (v :: vs)

theorem indexed_effect (array next n h) :
    effect (indexed array next n) h = (slots h array next n).map fun vs => (vs,h) := by
  induction n generalizing next with
  | zero => rfl
  | succ n ih =>
    rw [indexed,sequence,load_effect,slots]
    cases ObjectBox.read h array (Assign.indexKey next) with
    | none => rfl
    | some v =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
      rw [sequence,ih]
      cases slots h array (next+1) n <;> rfl

theorem indexed_iff {array start n h vs} :
    Flow.Runs machine (indexed array start n) h vs h ↔ Loaded h array start n vs := by
  rw [Flow.Linear.runs_iff,indexed_effect,← loaded_iff]
  cases slots h array start n with
  | none => exact ⟨(fun no => nomatch no),(fun no => nomatch no)⟩
  | some x =>
    constructor <;> intro eq <;> cases eq <;> rfl

def arguments (cls : Class) : Code (List V) :=
  (builtin cls.id (key "apply") applyId).bind fun _ =>
  .read fun h =>
  fetch (objectId h "obj") fun _ =>
  fetch (objectId h "arr") fun array =>
  (load array Assign.lengthKey).bind fun
    | .primitive (.number len) =>
      fetch (Arrays.asLength len) fun n =>
      insist (decide (n ≤ 128)) (indexed array 0 n)
    | _ => .blocked "expected numeric array length"

theorem arguments_effect (cls m) :
    effect (arguments cls) m.heap = (applyArgs m cls).map fun vs => (vs,m.heap) := by
  rw [arguments,sequence,builtin_effect,applyArgs]
  cases decide (ObjectBox.read m.heap cls.id (key "apply") = some (.object applyId))
  · rfl
  dsimp only [guard,Option.pure_def]
  rw [ite_eq_left rfl,ite_eq_left rfl]
  dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
  cases objectId m.heap "obj" with
  | none => rfl
  | some _ =>
    dsimp only [fetch,Option.bind_some]
    cases objectId m.heap "arr" with
    | none => rfl
    | some array =>
      dsimp only [Option.bind_some]
      rw [sequence,load_effect]
      cases ObjectBox.read m.heap array Assign.lengthKey with
      | none => rfl
      | some v =>
        cases v with
        | primitive x =>
          cases x with
          | number len =>
            dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
            cases Arrays.asLength len with
            | none => rfl
            | some n =>
              dsimp only [fetch,Option.bind_some]
              by_cases ok : n ≤ 128
              · rw [insist,decide_eq_true ok,ite_eq_left rfl,ite_eq_left ok]
                exact indexed_effect ..
              · rw [insist,decide_eq_false ok,ite_eq_right ok]
                rfl
          | _ => rfl
        | _ => rfl

def actuals (cls : Class) : Option (List V) → Code (List V)
  | none => arguments cls
  | some vs => .done vs

theorem actuals_effect (cls args m) :
    effect (actuals cls args) m.heap = (callArgs m cls args).map fun vs => (vs,m.heap) := by
  cases args with
  | none => exact arguments_effect cls m
  | some _ => rfl

def reject (name : String) (args : Option (List V)) : Script Unit :=
  .read fun m =>
  fetch (m.lookup name) fun cls =>
  (isolate m.heap (actuals cls args)).bind fun _ =>
  fetch (withoutNew m cls) fun
    | (.typeError,t) => .write {m with heap := t} (.done ())
    | _ => .blocked "expected class call TypeError"

theorem reject_effect (name args m) :
    effect (reject name args) m = (callError m name args).map fun t => ((),t) := by
  rw [reject,effect,callError]
  cases m.lookup name with
  | none => rfl
  | some cls =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,isolate_eq,actuals_effect]
    cases callArgs m cls args with
    | none => rfl
    | some _ => cases cls <;> rfl

end JsProof.Test262.ClassDefault.DefaultFlow
