import FlowClassLineageObserve

/-! Log the completion only after the prototype operation. A direct
    call must resolve the inherited isPrototypeOf method before its
    argument is evaluated. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectLineage.LineageFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (Brand)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)

def report (event : Event) (v : Answer) : Code Answer :=
  .read fun h => .write (record h event) (.done v)

def get (reflect : Bool) (x : V) : Code Answer :=
  (if reflect then Flow.PrototypeGraph.reflectGet x else
    Flow.PrototypeGraph.objectGet realm x).bind fun r =>
  report (.get reflect x r) r

theorem get_effect (reflect x h) :
    effect (get reflect x) h = query h reflect x := by
  rw [get,sequence,query]
  cases reflect with
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,Flow.PrototypeGraph.reflectGet_effect]
    cases Lineage.reflectGet h x with
    | none => rfl
    | some p => cases p; rfl
  | false =>
    rw [ite_eq_right (by decide),ite_eq_right (by decide),Flow.PrototypeGraph.object_effect]
    cases Lineage.objectGet realm h x with
    | none => rfl
    | some p => cases p; rfl

def ensure : V → Code Unit
  | .object i => (load i (key "isPrototypeOf")).bind fun v =>
    insist (decide (some v = some (.object isPrototypeId))) (.done ())
  | _ => .blocked "primitive method lookup"

theorem ensure_effect (v h) : effect (ensure v) h = (guard (available h v) : Option Unit).map
    fun a => (a,h) := by
  cases v with
  | object i =>
    have readOnce := loaded i (key "isPrototypeOf") h
    unfold Reads at readOnce
    rw [ensure,sequence,readOnce,available]
    cases read h i (key "isPrototypeOf") with
    | none => rfl
    | some v =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      cases decide (some v = some (.object isPrototypeId)) <;> rfl
  | _ => rfl

def member (receiver x : V) : Code Answer :=
  (Flow.PrototypeGraph.inherited realm receiver x).bind fun r =>
  report (.membership receiver x r) (r.map flag)

theorem member_effect (receiver x h) :
    effect (member receiver x) h = membership h receiver x := by
  rw [member,sequence,Flow.PrototypeGraph.inherited_effect,membership]
  cases Lineage.isPrototypeOf realm h receiver x with
  | none => rfl
  | some p => cases p; rfl

def testObject (id : ObjectId) : V → Code Answer
  | .object i =>
    (load id (key "prototype")).bind fun
      | .object proto =>
        (Flow.PrototypeGraph.contains i proto).bind fun b => .done (.normal (flag b))
      | _ => .done .typeError
  | _ => .done (.normal (flag false))

def test : V → V → Code Answer
  | v,.object id => .read fun h =>
    if !callable h id then .done .typeError else testObject id v
  | _,_ => .done .typeError

theorem test_effect (v f h) : effect (test v f) h = instanceOf h v f := by
  cases f with
  | object id =>
    dsimp only [test,effect,instanceOf]
    cases callable h id with
    | false => rfl
    | true =>
      cases v with
      | object i =>
        have seen := loaded id (key "prototype") h
        unfold Reads at seen
        rw [ite_eq_right (by decide),ite_eq_right (by decide)]
        rw [testObject,sequence,seen]
        cases read h id (key "prototype") with
        | none => rfl
        | some proto =>
          cases proto with
          | object b =>
            dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
            rw [sequence,Flow.PrototypeGraph.contains_effect]
            cases Lineage.contains h i b <;> rfl
          | _ => rfl
      | _ => rfl
  | _ => rfl

end JsProof.Test262.ObjectLineage.LineageFlow
