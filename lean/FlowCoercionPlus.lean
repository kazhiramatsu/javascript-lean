import FlowCoercionOperand
import ObjectStringConversion

/-!
Relate unary plus to the same ToNumber judgment used by Test262
string methods. The primitive codec is fixed on numeric text. The
remaining operations (including the RegExp query) are unrestricted.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000
namespace JsProof.Flow.SourceConversion
open Objects (Outcome)
open Objects.Conversion (Hint)
open Objects.Strings (Ops Codec Coerced coerce)
open Proxy (Agrees lift)
variable {sys : Machine} {m : Module} {s t : World} {ops : Ops Slots}
  {x : Val} {r : Reply} {A : Type}

theorem unary_plus_plan (m : Module) (x : Val) :
    unaryOp m .pos x = Act.bind (primitive m (some .number) x) fun v =>
      Act.lift "unary conversion" (primitiveUnary .pos v) := by
  cases x with
  | primitive d =>
    rw [unaryOp,primitive.eq_def]
    dsimp only [Act.bind,Act.pure,Plan.bind]
    cases primitiveUnary .pos (.primitive d) <;> rfl
  | _ => rfl

theorem positive_eq {codec : Codec} (parse : codec.parse = Test262.NumericText.toNumber) (v : Val) :
    (codec.asNumber v).map (fun c => lift (c.map number)) = primitiveUnary .pos v := by
  cases v with
  | primitive d =>
    cases d with
    | flag b => cases b <;> rfl
    | text str =>
      rw [Codec.asNumber,parse,primitiveUnary]
      cases Test262.NumericText.toNumber str <;> rfl
    | _ => rfl
  | _ => rfl

theorem commit_coercion (f : A → Val) (step : Val → Option (Objects.Completion A))
    (answer : Val → Option Reply) (why : String)
    {hint : Hint} (ready : Ready sys m ops.conversion ops.toPrimitive s (some hint) x)
    (same : ∀ v, (step v).map (fun c => lift (c.map f)) = answer v) :
    Agrees sys (Act.bind (primitive m (some hint) x) fun v => Act.lift why (answer v))
      s ((coerce ops s.heap x hint step).map (Outcome.map f)) := by
  let first := Objects.Conversion.Exotic.run ops.conversion ops.toPrimitive s.heap (some hint) x
  let next := fun (v : Val) (h : Heap) => (step v).map fun c => (c.map f,h)
  have order : (coerce ops s.heap x hint step).map (Outcome.map f) =
      first.bind (fun o => o.bind next) := by
    change (first.bind (fun o => o.bind fun v h => (step v).map fun c => (c,h))).map
      (Outcome.map f) = _
    cases first with
    | none => rfl
    | some pair =>
      obtain ⟨c,h⟩ := pair
      cases c with
      | normal v =>
        dsimp only [Option.bind,Outcome.bind,next]
        cases step v <;> rfl
      | _ => rfl
  rw [order]
  apply Agrees.chain (agrees ready)
  intro v h _
  rw [← same]
  dsimp only [next]
  cases step v with
  | none => exact Agrees.stops _
  | some => exact Runs.done

theorem positive_agrees (parse : ops.codec.parse = Test262.NumericText.toNumber)
    (ready : Ready sys m ops.conversion ops.toPrimitive s (some .number) x) :
    Agrees sys (unaryOp m .pos x) s
      ((Objects.Strings.toNumber ops s.heap x).map (Outcome.map number)) := by
  rw [unary_plus_plan]
  exact commit_coercion number ops.codec.asNumber _ _ ready (positive_eq parse)

theorem positive_iff (parse : ops.codec.parse = Test262.NumericText.toNumber)
    (ready : Ready sys m ops.conversion ops.toPrimitive s (some .number) x) :
    Runs sys (unaryOp m .pos x) s r t ↔
      ∃ c h, Coerced ops s.heap x .number ops.codec.asNumber (c,h) ∧
        r = lift (c.map number) ∧ t = {s with heap := h} := by
  rw [(positive_agrees parse ready).iff]
  constructor
  · rintro ⟨c,h,run,rfl,rfl⟩
    obtain ⟨⟨a,h'⟩,hit,eq⟩ := Objects.Assign.map_some run
    cases eq
    exact ⟨a,h',Objects.Strings.coerce_iff.mp hit,rfl,rfl⟩
  · rintro ⟨c,h,ok,rfl,rfl⟩
    refine ⟨c.map number,h,?_,rfl,rfl⟩
    rw [Objects.Strings.toNumber,Objects.Strings.coerce_iff.mpr ok]
    rfl

end JsProof.Flow.SourceConversion
