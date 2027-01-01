import FlowClassLineageBuiltin

/-! Calls of class constructors fail. Constructibility of both
    Target and NewTarget is checked before attempting a constructor
    body. A Symbol or BigInt constructor is valid as NewTarget alone. -/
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

def route (i actual : ObjectId) (vs : List V) : Code Answer :=
  if i == Brand.ordinary.ctor then forward actual vs
  else .read fun h =>
    match function h i with
    | some .subclass =>
      fetch (h.node i) fun o =>
      insist (o.prototype == some Brand.ordinary.ctor) (forward actual vs)
    | some (.ordinary params items) => custom actual params items vs
    | some _ => .blocked "unsupported constructor body"
    | none => insist (i == actual) (builtinBody i vs)

def build (target : V) (other : Option V) (vs : List V) : Code Answer :=
  .read fun h =>
  let replacement := other.getD target
  if !constructible h target then .done .typeError
  else if !constructible h replacement then .done .typeError
  else if rejectsConstruction target then .done .typeError
  else match target, replacement with
    | .object i,.object actual => route i actual vs
    | _,_ => .blocked "non-object constructor"

theorem build_effect (target other vs h) :
    effect (build target other vs) h = construct h target other vs := by
  dsimp only [build,effect,construct]
  generalize other.getD target = replacement
  cases target with
  | object i =>
    cases constructible h (.object i) with
    | false => rfl
    | true =>
      cases replacement with
      | object actual =>
        cases constructible h (.object actual) with
        | false => rfl
        | true =>
          cases rejectsConstruction (.object i) with
          | true => rfl
          | false =>
            dsimp only [route]
            cases i == Brand.ordinary.ctor with
            | true =>
              exact forward_effect actual vs h
            | false =>
              repeat rw [ite_eq_right (by decide)]
              rw [effect]
              cases function h i with
              | none =>
                dsimp only
                cases i == actual with
                | false => rfl
                | true => exact builtin_effect i vs h
              | some fn =>
                cases fn with
                | ordinary params items => exact custom_effect actual params items vs h
                | subclass =>
                  dsimp only
                  cases h.node i with
                  | none => rfl
                  | some o =>
                    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
                    cases o.prototype == some Brand.ordinary.ctor with
                    | false => rfl
                    | true => exact forward_effect actual vs h
                | _ => rfl
      | _ => rfl
  | _ => rfl

def invokeBody : V → List V → Code Answer
  | .object id,vs =>
    .read fun h =>
    if !call.isCallable h (.object id) then .done .typeError
    else if id == Brand.ordinary.ctor then box .call vs
    else match function h id with
      | some .arguments => (argumentObject vs).bind fun v => .done (.normal v)
      | some .subclass => .done .typeError
      | _ => .blocked "unsupported call body"
  | _,_ => .done .typeError

theorem invoke_body (v vs h) : effect (invokeBody v vs) h = call h v vs := by
  cases v with
  | object id =>
    dsimp only [invokeBody,effect,call]
    cases call.isCallable h (.object id) with
    | false => rfl
    | true =>
      cases id == Brand.ordinary.ctor with
      | true => exact box_effect .call vs h
      | false =>
        cases function h id with
        | none => rfl
        | some fn => cases fn <;> rfl
  | _ => rfl

end JsProof.Test262.ObjectLineage.LineageFlow
