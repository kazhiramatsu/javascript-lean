import ObjectTemporalCoerceOptionRealm

/-!
Coercion uses the same ToPrimitive and ToString judgments as string
methods. Prove the log for arbitrary returned UTF-16 text. Symbol
values fail in ToString even when their description would be legal.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.CoerceOption
open Options (Field ascii)
open Values (Number Text)

def Sample.completion (x : Text) : Sample → Completion Text
  | .null => .normal (ascii "null")
  | .yes => .normal (ascii "true")
  | .no => .normal (ascii "false")
  | .symbol => .typeError
  | .number | .big => .normal (ascii "2")
  | .plain => .normal (ascii "[object Object]")
  | .observer => .normal x

def Sample.trace : Sample → List Event
  | .observer => [.read .string,.invoke .string]
  | _ => []

variable (config : Object)

theorem no_hook (x : Text) (log : List Event) :
    conversion.get (realm config x log) 2 (.symbol ops.toPrimitive) =
      some (.normal .undef,realm config x log) := rfl

theorem object_string (x : Text) (log : List Event) :
    plain (realm config x log) = some (.normal (.primitive (.text (ascii "[object Object]"))),realm config x log) := rfl

theorem observed (x : Text) (log : List Event) :
    Conversion.Exotic.Converts conversion ops.toPrimitive (realm config x log) (some .string)
      Sample.observer.value (.normal (.primitive (.text x)),realm config x (log ++ Sample.observer.trace)) := by
  apply Conversion.Exotic.run_iff.mp
  change _ = some (_,realm _ _ (log ++ [.read .string,.invoke .string]))
  rw [show log ++ [Event.read .string,.invoke .string] =
      (log ++ [.read .string]) ++ [.invoke .string] by rw [List.append_assoc]; rfl]
  rfl

def Converts (x : Text) (sample : Sample) (log : List Event) :=
  Strings.Coerced ops (realm config x log) sample.value .string ops.codec.asText
    (sample.completion x,realm config x (log ++ sample.trace))

theorem converts (x : Text) (ok : Strings.allowed x = true) (sample : Sample) (log : List Event) :
    Converts config x sample log := by
  cases sample
  case observer =>
    refine .value (observed config x log) ?_
    change (do
      let s ← some x
      if Strings.allowed s then some (Completion.normal s) else none) = some (.normal x)
    dsimp only [Bind.bind,Option.bind]
    rw [ok]
    rfl
  all_goals
    apply Strings.coerce_iff.mp
    rw [show Sample.trace _ = [] by rfl,List.append_nil]
    rfl

theorem run (x : Text) (ok : Strings.allowed x = true) (sample : Sample) :
    Strings.toText ops (realm config x) sample.value =
      some (sample.completion x,realm config x sample.trace) :=
  Strings.coerce_iff.mpr (converts config x ok sample [])

end JsProof.Objects.Temporal.CoerceOption
