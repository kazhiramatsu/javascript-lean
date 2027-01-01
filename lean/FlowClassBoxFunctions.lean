import FlowClassBoxLiteral
import FlowClassSeries
import Test262ObjectBoxRun
import Test262CompoundAccessRealm

/-! Allocation of a constant function and its paired prototype. The
    prototype references the newly allocated function, not a prior
    function with an equal body. Raising an error is another allocation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectBox.BoxFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)

open Flow.Linear.Commands (receipt)

def function (v : V) : Code V :=
  .read fun h =>
  let id := h.nodes.length
  let fn := (functionObject 0).put (key "prototype") (.data (.object (id+1)) true false false)
  let proto : Object := {prototype := some Brand.ordinary.prototype, properties := [(key "constructor",.data (.object id) true false true)]}
  (emit (fun s : World => s.allocate fn)).bind fun _ =>
  (emit (fun s : World => s.allocate proto)).bind fun _ =>
  .read fun t =>
  .write {t with extra := {t.extra with functions := (id,v)::t.extra.functions}}
    (.done (.object id))

theorem function_effect (v h) : effect (function v) h = some (generated h v) := by rfl

def raise (kind : CompoundAccess.ErrorKind) : Code (Objects.Completion V) :=
  .read fun h =>
  fetch (ObjectBox.lookup h kind.binding) fun
    | .object ctor =>
      (load ctor (key "prototype")).bind fun
        | .object proto =>
          (emit (fun s : World => s.allocate {prototype := some proto})).bind fun id =>
            .done (.throwValue (.object id))
        | _ => .blocked "non-object error prototype"
    | _ => .blocked "non-object error constructor"

theorem raise_effect (kind h) :
    effect (raise kind) h = CompoundAccess.raiseError kind h := by
  rw [raise,effect,CompoundAccess.raiseError]
  cases ObjectBox.lookup h kind.binding with
  | none => rfl
  | some v =>
    cases v with
    | object ctor =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,load_effect]
      cases ObjectBox.read h ctor (key "prototype") with
      | none => rfl
      | some proto => cases proto <;> rfl
    | _ => rfl

def push (name : String) (v : V) : Code Unit :=
  .read fun h =>
  fetch (ObjectBox.lookup h name) fun
    | .object i =>
      insist (h.extra.arrays.contains i) <|
      fetch (h.node i) fun obj =>
      fetch (Arrays.lengthOf obj) fun
        | (n,true) =>
          insist (decide (n < Arrays.maxLength)) <|
          let k := Assign.indexKey n
          insist (decide (k.arrayIndex = some n) && (obj.own k).isNone) <|
          match Arrays.writeElement obj n true k v with
          | (true,t) => .write (h.setNode i t) (.done ())
          | _ => .blocked "rejected array write"
        | _ => .blocked "non-writable array length"
    | _ => .blocked "expected array binding"

theorem push_effect (name v h) :
    effect (push name v) h = (ObjectBox.push h name v).map receipt := by
  rw [push,effect,ObjectBox.push]
  cases ObjectBox.lookup h name with
  | none => rfl
  | some a =>
    cases a with
    | object i =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      cases h.extra.arrays.contains i with
      | false => rfl
      | true =>
        dsimp only [insist,guard,decide_true,ite_true,Option.pure_def,Option.bind_some]
        cases h.node i with
        | none => rfl
        | some obj =>
          dsimp only [fetch,Option.bind_some]
          cases Arrays.lengthOf obj with
          | none => rfl
          | some entry =>
            rcases entry with ⟨n,_|_⟩
            · rfl
            dsimp only [fetch,Option.bind_some]
            rw [ite_eq_left (Eq.refl true)]
            rw [ite_eq_left (Eq.refl true)]
            dsimp only [Option.bind_some]
            by_cases lt : n < Arrays.maxLength
            · rw [decide_eq_true lt]
              rw [ite_eq_left lt]
              let k := Assign.indexKey n
              cases decide (k.arrayIndex = some n) && (obj.own k).isNone with
              | false => rfl
              | true =>
                cases Arrays.writeElement obj n true k v with
                | mk ok t => cases ok <;> rfl
            · rw [decide_eq_false lt]
              rw [ite_eq_right lt]
              rfl
    | _ => rfl

end JsProof.Test262.ObjectBox.BoxFlow
