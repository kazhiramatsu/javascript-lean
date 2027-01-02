import FlowClassStringGuardAccess

/-! After allocating a RegExp, install its matcher slot before the next argument. Successful evaluation records freshness, the own lastIndex field and the brand. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringGuard.GuardFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms Cell)
open StringScripts (World)
open StringScripts.StringFlow (V Code fire fires)
open StringRegExp (Realm)
open PrimitiveHome (key)

open StringRegExp (create)

def heap : Cell Realm World where
  get := Realm.heap
  put r h := {r with heap := h}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def literal (kind : StringRegExp.Literal) : CallCode ObjectId :=
  (heap.embed (Flow.Linear.emit fun h => h.allocate kind.node)).bind fun i =>
    match kind with
    | .ordinary => .done i
    | .dot => .read fun r => .write {r with slots := i :: r.slots} (.done i)

theorem literal_effect (kind r) :
    effect (literal kind) r = some (create r kind) := by
  cases kind <;> rfl

def argument : Arg → CallCode V
  | .literal d => .done (.primitive d)
  | .dot => (literal .dot).bind fun i => .done (.object i)

theorem argument_effect (xs r) :
    effect (Flow.Events.compile argument xs) r = some (args r xs) := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | literal d =>
      rw [Flow.Events.compile,sequence,argument,effect,Option.bind_eq_bind,Option.bind_some,sequence,ih]
      rfl
    | dot =>
      rw [Flow.Events.compile,sequence,argument,sequence,literal_effect]
      dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
      rw [sequence,ih]
      rfl

theorem result {r t xs vs} (ok : Evaluated r xs vs t) :
    args r xs = (vs,t) := by
  induction ok with
  | done => rfl
  | literal _ ih => rw [args,ih]
  | dot eq _ _ _ _ ih => rw [args,eq];dsimp only;rw [ih]

theorem evaluated_iff {r t xs vs} :
    Runs machine (Flow.Events.compile argument xs) r vs t ↔ Evaluated r xs vs t := by
  rw [Flow.Linear.runs_iff,argument_effect,Option.some.injEq]
  constructor
  · intro eq
    have ok := evaluated r xs
    rw [eq] at ok
    exact ok
  exact result

end JsProof.Test262.StringGuard.GuardFlow
