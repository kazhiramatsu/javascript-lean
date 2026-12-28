import Test262RegExpResultSetup

/-! Dynamic exec returns the captured result unchanged. Script getters
that poison particular properties produce fresh Test262Error instances.
Only declared function identities enter these two paths. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpResult
open Objects
open StringScripts (World State)
open Values (Text)

def base (c : Context) := RegExpMatches.ops (some c.source) c.methods

def getter (c : Context) : Calls State := fun i self args h =>
  if c.poisons.contains i then StringScripts.raiseError h
  else (base c).exec.getter i self args h

theorem throws {c : Context} (bad : c.poisons.contains i = true) (self args h) :
    getter c i self args h = StringScripts.raiseError h := by
  rw [getter,ite_eq_left bad]

def ops (c : Context) : Objects.RegExpMatches.Ops State :=
  let prior := (base c).exec.strings.conversion
  {base c with
    exec.getter := getter c
    exec.strings.conversion.callable := fun h v =>
      decide (v = .object c.fn) || prior.callable h v
    exec.strings.conversion.call := fun h v self args =>
      if v = .object c.fn then some (.normal (.object c.result),h)
      else prior.call h v self args}

theorem captured (c : Context) (h : World) (s : Text) :
    (ops c).exec.strings.conversion.callable h (.object c.fn) = true ∧
    RegExpExec.call (ops c).exec c.rx s (.object c.fn) h =
      some (.normal (.object c.result),h) := by
  change (decide (Objects.Value.object c.fn = .object c.fn) || _) = true ∧
    (if Objects.Value.object c.fn = .object c.fn then some _ else _) = _
  rw [decide_eq_true rfl,ite_eq_left rfl]
  exact ⟨rfl,rfl⟩

theorem returned {c : Context} (s : Text)
    (found : RegExpExec.Read (ops c).exec h c.rx RegExpExec.execKey (.normal (.object c.fn),h)) :
    RegExpExec.Executes (ops c).exec h c.rx s (.normal (some c.result),h) := by
  obtain ⟨yes,call⟩ := captured c h s
  exact Outcome.Follows.normal found (.user yes (.normal call rfl))

end JsProof.Test262.RegExpResult
