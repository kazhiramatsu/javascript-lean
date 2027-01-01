import FlowConversionBig
import FlowErrorString

/-!
Match conversion calls to a primitive execution and a pure continuation.
A direct symbol takes the special String(symbol) path. The global
number tests take ToNumber, while Number(value) first takes ToNumeric.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.ConversionCall
open Objects (Outcome)
open Objects.Conversion (Operations)
open SourceConversion (Ready)
open Proxy (Agrees lift)
variable {sys : Machine} {m : Module} {s t : World} {x : Val} {out : Reply}
  {op : Operations Slots} {sym : Nat} {ops : Objects.Strings.Ops Slots}

def numeric (op : Operations Slots) (sym : Nat) (h : Heap) (x : Val) : Option (Outcome Slots Val) :=
  (Objects.Conversion.Exotic.run op sym h (some .number) x).bind fun result =>
    result.bind fun v u => (SourceConversion.numeric v).map fun c => (c,u)

theorem numeric_agrees (ready : Ready sys m op sym s (some .number) x) :
    Agrees sys (SourceConversion.numberOf m x) s (numeric op sym s.heap x) := by
  rw [SourceConversion.number_plan,numeric]
  apply Agrees.chain (SourceConversion.agrees ready)
  intro v h _
  exact SourceConversion.pure_result (SourceConversion.numeric_eq v) _

def convertInt (v : Val) (h : Heap) : Option (Outcome Slots Val) :=
  match v with
  | .primitive (.big z) => some (.normal (Flow.number (.ofInt z)),h)
  | .primitive (.number n) => some (.normal (Flow.number n),h)
  | _ => none

theorem convert_agrees (v : Val) : Agrees sys (afterNumeric v) s (convertInt v s.heap) := by
  cases v with
  | primitive d => cases d <;> first | exact Runs.done | exact Agrees.stops _
  | _ => exact Agrees.stops _

theorem number_agrees (ready : Ready sys m op sym s (some .number) x) :
    Agrees sys (toNumber m x) s
      ((numeric op sym s.heap x).bind fun result => result.bind convertInt) :=
  Agrees.chain (numeric_agrees ready) (fun _ _ _ => convert_agrees _)

theorem number_big (z : Int) (rest : List Val) :
    Runs sys (invoke m .number (big z :: rest)) s out t ↔
      out = .ok (Flow.number (.ofInt z)) ∧ t = s :=
  Runs.done_iff.trans (and_congr eq_comm eq_comm)

theorem reject_big (z : Int) :
    Runs sys (SourceConversion.unaryOp m .pos (big z)) s out t ↔
      out = .error .typeError ∧ t = s :=
  Runs.done_iff.trans (and_congr eq_comm eq_comm)

theorem global_agrees (test : Values.Datum → Bool)
    (parse : ops.codec.parse = Test262.NumericText.toNumber)
    (ready : Ready sys m ops.conversion ops.toPrimitive s (some .number) x) :
    Agrees sys (global m test x) s (((Objects.Strings.toNumber ops s.heap x).map
      (Outcome.map Flow.number)).map (Outcome.map (observe test))) :=
  (SourceConversion.positive_agrees parse ready).mapValue _

theorem string_agrees (ordinary : ∀ id, x ≠ .symbol id) (codec : ops.codec = Errors.codec)
    (ready : Ready sys m ops.conversion ops.toPrimitive s (some .string) x) :
    Agrees sys (toStringValue m x) s
      ((Objects.Strings.toText ops s.heap x).map (Outcome.map text)) := by
  have step := (Errors.render_agrees codec ready).mapValue text
  cases x with
  | symbol id => exact False.elim (ordinary id rfl)
  | _ => exact step

theorem direct_symbol (w : WellKnown) (rest : List Val) :
    Runs sys (invoke m .string (.symbol w.id :: rest)) s out t ↔
      out = .ok (text (ascii ("Symbol(Symbol." ++ w.name ++ ")"))) ∧ t = s := by
  change Runs sys (toStringValue m (.symbol w.id)) s out t ↔ _
  rw [toStringValue,WellKnown.decoded]
  exact Runs.done_iff.trans (and_congr eq_comm eq_comm)

end JsProof.Flow.ConversionCall
