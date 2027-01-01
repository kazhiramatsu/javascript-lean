import FlowClassValueCall

/-! Field definitions follow evaluation. The restricted eval form
    accepts exactly the parser's receiver read. The same state
    is threaded through method definition and both field phases. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassFieldValue.ValueFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Values (Datum Text)
open ObjectBox (World)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (noCalls no_calls)
open Flow.Linear (Cell isolate isolate_eq)
open Flow.Linear.Commands (receipt)

def concatenate (id : ObjectId) (source : String) (tail : Text) : Code V :=
  (read id source).bind fun
    | .primitive (.text first) => .done (.primitive (.text (first ++ tail)))
    | _ => .blocked "expected source string"

theorem concatenate_effect (id source tail s) :
    effect (concatenate id source tail) s = ClassFieldValue.concatenate s id source tail := by
  rw [concatenate,sequence,read_effect,ClassFieldValue.concatenate]
  cases ObjectBox.read s.heap id (key source) with
  | none => rfl
  | some v =>
    cases v with
    | primitive d => cases d <;> rfl
    | _ => rfl

def expression (stat hidden : Bool) (id : ObjectId) (name : String) : Input → Code V
  | .value d => .done (.primitive d)
  | .function fn => closure stat hidden id name fn
  | .concatenate label tail => concatenate id label tail
  | .evaluated src tail =>
    insist (decide (src = FunctionMetadata.ascii "this.g")) (concatenate id "g" tail)
  | .invoke fn => call id fn

theorem expression_effect (stat hidden id name x s) :
    effect (expression stat hidden id name x) s = evaluate s stat hidden id name x := by
  cases x with
  | value => rfl
  | function => exact closure_effect ..
  | concatenate => exact concatenate_effect ..
  | evaluated src tail =>
    rw [expression,test,evaluate]
    cases decide (src = FunctionMetadata.ascii "this.g") with
    | false => rfl
    | true => exact concatenate_effect ..
  | invoke => exact call_effect ..

def member (x : Item) : Code Unit :=
  .read fun s =>
  match x.member with
  | .method name body =>
    let id := s.home x.stat
    (closure x.stat false id name ⟨false,[],body⟩).bind fun v =>
    define id name (.data v true false true)
  | .field hidden name input =>
    fetch (s.receiver x.stat) fun id =>
    (expression x.stat hidden id name input).bind fun v =>
    write hidden id name v

theorem member_effect (x s) :
    effect (member x) s = (x.install s).map receipt := by
  rw [member,effect,Item.install]
  cases x.member with
  | method name body =>
    dsimp only
    rw [sequence,closure_effect]
    exact define_effect ..
  | field hidden name input =>
    dsimp only
    cases s.receiver x.stat with
    | none => rfl
    | some id =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,expression_effect]
      cases evaluate s x.stat hidden id name input with
      | none => rfl
      | some pair => exact write_effect ..

theorem members (items s) :
    effect (Flow.Series.compile member items) s = (install s items).map receipt :=
  Flow.Linear.Commands.series member_effect (fun _ => rfl) (fun _ _ _ => rfl) s items

end JsProof.Test262.ClassFieldValue.ValueFlow
