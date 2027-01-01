import FlowWorld

/-! Every representable Test262 completion denotes a distinct Flow exit. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Observation

def exit (f : B → A) : Objects.Completion B → Exit A
  | .normal b => .ok (f b)
  | .typeError => .error .typeError
  | .throwValue x => .error (.throwValue x)

def record : Exit A → Option (Objects.Completion A)
  | .ok a => some (.normal a)
  | .error .typeError => some .typeError
  | .error (.throwValue v) => some (.throwValue v)
  | _ => none

theorem record_sound {out : Exit A} {answer : Objects.Completion A}
    (seen : record out = some answer) : out = exit id answer := by
  cases out with
  | ok => cases seen; rfl
  | error e => cases e <;> cases seen <;> rfl

theorem record_exit (c : Objects.Completion A) : record (exit id c) = some c := by
  cases c <;> rfl

theorem same_exit {a b : Objects.Completion A} (eq : exit id a = exit id b) : a = b :=
  Option.some.inj ((record_exit a).symm.trans ((congrArg record eq).trans (record_exit b)))

end JsProof.Flow.Observation
