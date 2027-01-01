import FlowClassStringJoin

/-! String-call inputs include constructor coercions and shifted lengths.
    Evaluate each operand exactly once, sharing all wrapper allocations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCalls.ArgumentFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open Flow.Linear.Gate (changed)
open Flow.Linear (effect_of_implements)
open StringScripts (World State Argument)
open StringScripts.StringFlow (Code OutcomeCode V fires fire get get_effect dispatch dispatch_effect
  object basic basic_effect operand operand_effect)

theorem require {p : Prop} [Decidable p] {A : Type} {x : Code A} {h f}
    (next : p → effect x h = f) :
    effect (insist (decide p) x) h = (do guard p; f) := by
  by_cases ok : p
  · unfold guard
    rw [decide_eq_true ok,ite_eq_left ok]
    exact next ok
  unfold guard
  rw [decide_eq_false ok,ite_eq_right ok]
  rfl

def asText (v : V) : OutcomeCode Text := Flow.PatternActions.text methods ops v

theorem asText_effect (v h) : effect (asText v) h = Strings.toText ops h v :=
  effect_of_implements (Flow.PatternActions.text_iff (ops := ops) models v) h

def convert (boxed : Bool) (x : Argument) : Code V :=
  (operand x).bind fun
  | .symbol _ => .blocked "symbol conversion"
  | v => (asText v).bind fun
    | .normal s =>
      if boxed then basic (.boxed (.datum (.text s))) else .done (.primitive (.text s))
    | _ => .blocked "conversion did not produce text"

theorem convert_effect (boxed x h) : effect (convert boxed x) h = converted boxed x h := by
  dsimp only [convert,converted]
  apply receiving (operand_effect x h)
  intro v t
  cases v with
  | symbol => rfl
  | primitive | object =>
    dsimp only
    apply receiving (asText_effect _ t)
    intro result u
    cases result with
    | normal s =>
      cases boxed
      · rfl
      · exact basic_effect (.boxed (.datum (.text s))) u
    | _ => rfl

def measured (name : String) (byCall : Bool) : Code Text := .read fun h =>
  fetch (h.extra.read name) fun v =>
  if byCall then
    match v with
    | .object id => (get id Conversion.toStringKey).bind fun
      | .normal f => (applyMethod f v).bind fun
        | .normal (.primitive (.text s)) => .done s
        | _ => .blocked "toString did not return a string"
      | _ => .blocked "toString lookup failed"
    | _ => .blocked "toString receiver"
  else fetch (contents h v) .done

theorem measure_effect (name byCall h) :
    effect (measured name byCall) h = measure h name byCall := by
  rw [measured,effect,measure]
  apply Reads.visit
  intro v
  cases byCall
  · apply Reads.visit
    intros
    rfl
  cases v with
  | object i =>
    apply receiving (get_effect i Conversion.toStringKey h)
    intro status t
    cases status with
    | normal f =>
      apply receiving (apply_effect f (.object i) [] t)
      intro result u
      cases result with
      | normal v =>
        cases v with
        | primitive d => cases d <;> rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

def input : Input → Code V
  | .plain x => operand x
  | .string boxed x => convert boxed x
  | .list items => fetch (Arrays.construct (some 1) (items.map Objects.Value.primitive)) object
  | .immediate result => .done (.primitive (result.getD .undef))
  | .discarded _ => .done .undef
  | .different x y => .done (.primitive (.flag (!Harness.strict x y)))
  | .increment b n => insist (decide (n ≤ 9007199254740991)) <|
      .done (.primitive (.number (.ofNat (if b then n+1 else n))))
  | .length name byCall shift => (measured name byCall).bind fun s =>
    let z := StringSearch.amount s shift
    insist (decide (s.length ≤ 9007199254740991 ∧ shift.natAbs ≤ 2^53 ∧ z.natAbs ≤ 2^53))
      (.done (.primitive (.number (.ofInt z))))

theorem input_effect (x h) : effect (input x) h = x.eval h := by
  cases x with
  | plain a => exact operand_effect a h
  | string boxed a => exact convert_effect boxed a h
  | list items =>
    dsimp only [input,Input.eval,array]
    apply Reads.visit
    intros
    rfl
  | increment =>
    dsimp only [input,Input.eval]
    apply require
    intro _
    rfl
  | length name byCall shift =>
    dsimp only [input,Input.eval]
    apply receiving (measure_effect name byCall h)
    intro units t
    apply require
    intro _
    rfl
  | _ => rfl

theorem args_effect (xs h) : effect (Flow.Events.compile input xs) h = args xs h := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [Flow.Events.compile,args]
    apply receiving (input_effect x h)
    intro _ t
    apply receiving (ih t)
    intros
    rfl

end JsProof.Test262.StringCalls.ArgumentFlow
