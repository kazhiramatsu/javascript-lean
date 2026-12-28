import Test262RegExpInvalidRealm

/-! A primitive-pattern constructor failure reaches either a lexical
catch and OrdinaryHasInstance, or the assertion helper's own check
of the thrown object's constructor. Abrupt completion prevents even
the method lookup on the not-yet-produced RegExp. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpInvalid
open Objects
open Values (Text)
open StringScripts (State World)

inductive Route where
  | catchError (suffix : Option Text)
  | assertThrows
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  target : RegExpFault.Input
  route : Route
  deriving Repr, DecidableEq, Lean.ToExpr

def check (p : Program) := p.target.failed

def Wrapped : Route → Prop
  | .catchError _ => harnessName.Read initial ∧
      RegExpMatch.Resolved raised.2 syntaxPath ∧ Reach raised.2 raised.1 syntaxPrototype
  | .assertThrows => syntaxName.Read initial ∧ inherited.Read raised.2

structure Verified (p : Program) : Prop where
  resolve : regexpName.Read initial
  primitive : ops.strings.isRegExp initial p.target.value = some (.normal false,initial)
  prototype : Get ops.getter initial ops.ctor RegExpConstructor.protoKey (.object ops.ctor)
    ops.fuel (.normal (.object ops.proto),initial)
  thrown : RegExpFault.Rejected ops syntaxPrototype p.target initial raised.1 raised.2
  caught : Wrapped p.route

theorem verified (ok : check p = true) : Verified p := by
  refine ⟨installed.2.2.1,rfl,installed.2.2.2,
    RegExpFault.prevents ok initial ops syntaxPrototype,?_⟩
  cases p.route with
  | catchError => exact ⟨installed.2.1,observed.1,observed.2.1⟩
  | assertThrows => exact ⟨installed.1,observed.2.2⟩

theorem Verified.interrupted (v : Verified p) (after : Objects.Value → World → Option (Outcome State Objects.Value)) :
    Outcome.after (RegExpFault.rejectedCall ops syntaxPrototype p.target initial) after =
      some (.throwValue (.object raised.1),raised.2) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,interrupt⟩ := v.thrown
  exact interrupt after

theorem Verified.violation (v : Verified p) : RegExpFault.Rejects p.target.pattern p.target.code := by
  obtain ⟨_,_,_,_,_,failed,_⟩ := v.thrown
  exact failed.invalid

end JsProof.Test262.RegExpInvalid
