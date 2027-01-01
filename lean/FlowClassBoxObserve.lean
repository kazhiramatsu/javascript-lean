import FlowClassBoxConvert

/-! Follow the actual prototype chain for method selection. Ordinary
    valueOf re-enters the conversion algorithm, while a wrapper-specific
    method reads its matching internal value. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectBox.BoxFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (effect machine sequence fetch insist emit)
open Flow.Linear.Commands (receipt)

def target (v : V) (ctor : Bool) : Code V :=
  match v with
  | .object i => load i (key (if ctor then "constructor" else "valueOf"))
  | _ => fetch (wrapperType v) fun b => .done (.object (if ctor then b.ctor else b.method))

theorem target_effect (v ctor h) :
    effect (target v ctor) h = (methodFor h v ctor).map fun x => (x,h) := by
  cases v with
  | object i =>
    rw [target,load_effect,methodFor]
  | primitive p =>
    dsimp only [target,methodFor]
    cases wrapperType (.primitive p) <;> rfl
  | symbol i =>
    dsimp only [target,methodFor]
    cases wrapperType (.symbol i) <;> rfl

def hasPrototype (b : Brand) : V → Code V
  | .object i =>
    .read fun h =>
    (contains b.prototype h.nodes.length i).bind fun yes => .done (flag yes)
  | _ => .done (flag false)

theorem hasPrototype_effect (b v h) :
    effect (hasPrototype b v) h = (inherits h b v).map fun x => (flag x,h) := by
  cases v with
  | object i =>
    rw [hasPrototype,effect,sequence,contains_effect,inherits]
    cases chain h b.prototype h.nodes.length i <;> rfl
  | _ => rfl

def unbox (v : V) : Code V :=
  match v with
  | .object i =>
    (load i (key "valueOf")).bind fun
      | .object f =>
        if f == Brand.ordinary.method then applyBox .valueOf v
        else .read fun h =>
          fetch (internal h i) fun original =>
          fetch (wrapperType original) fun b =>
          insist (f == b.method) (.done original)
      | _ => .blocked "valueOf is not a function"
  | _ => insist (wrapperType v).isSome (.done v)

theorem unbox_effect (v h) : effect (unbox v) h = valueOf h v := by
  cases v with
  | object i =>
    rw [unbox,sequence,load_effect,valueOf]
    cases read h i (key "valueOf") with
    | none => rfl
    | some fn =>
      cases fn with
      | object f =>
        dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
        cases f == Brand.ordinary.method with
        | true =>
          rw [ite_eq_left rfl,ite_eq_left rfl,apply_effect]
        | false =>
          rw [ite_eq_right (by decide),ite_eq_right (by decide),effect]
          cases internal h i with
          | none => rfl
          | some original =>
            dsimp only [fetch,Option.bind_some]
            cases wrapperType original with
            | none => rfl
            | some b =>
              dsimp only [fetch,Option.bind_some]
              cases f == b.method <;> rfl
      | _ => rfl
  | primitive p =>
    dsimp only [unbox,valueOf]
    cases (wrapperType (.primitive p)).isSome <;> rfl
  | symbol i =>
    dsimp only [unbox,valueOf]
    cases (wrapperType (.symbol i)).isSome <;> rfl

end JsProof.Test262.ObjectBox.BoxFlow
