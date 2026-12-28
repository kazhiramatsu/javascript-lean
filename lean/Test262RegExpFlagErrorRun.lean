import Test262RegExpFlagErrorSetup

/-! Resolve the source method on the actual receiver or through
Function.prototype.call, run up to the witnessed abrupt completion,
then read the thrown object's constructor in that post-state. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFlagError
open Objects
open Objects.RegExpFlagError (Method start Executed started)
open RegExpMatch (resolve Resolved resolved)
open Values (Text)

structure Program where
  input : Input
  method : Method
  argument : Values.Datum
  expected : Target
  deriving Lean.ToExpr

def kind : Method → RegExpProtocol.Kind
  | .matchMethod => .matches
  | .replaceMethod => .replace

def path (p : Program) (x : Context) :=
  match p.input with
  | .borrowed => (kind p.method).loan
  | .literal .. => (kind p.method).path x.id

def check (p : Program) : Bool :=
  match setup p.input with
  | none => false
  | some (x,h) =>
    resolve h (path p x) &&
      match start (ops x) p.method h x.id (.primitive p.argument) .undef with
      | some (.throwValue (.object i),t) => (received p.expected i).check t
      | _ => false

def Verified (p : Program) :=
  ∃ x h i t, Ready p.input x h ∧ Resolved h (path p x) ∧
    Executed (ops x) p.method h x.id (.primitive p.argument) .undef (.object i) t ∧
    (received p.expected i).Read t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next => cases ok
  next x h built =>
    obtain ⟨got,done⟩ := Bool.and_eq_true_iff.mp ok
    split at done
    next i t run => exact ⟨x,h,i,t,ready built,resolved got,started run,
      RegExpMatch.Lookup.read done⟩
    next => cases done

theorem unique_error (a : (received expected i).Read h)
    (b : (received other i).Read h) : expected = other := by
  have eq := Option.some.inj ((get_iff.mp a).symm.trans (get_iff.mp b))
  have fn : expected.fn = other.fn :=
    Objects.Value.object.inj (Objects.Completion.normal.inj (congrArg Prod.fst eq))
  cases expected <;> cases other
  · rfl
  · exact False.elim (distinct fn)
  · exact False.elim (distinct fn.symm)
  · rfl

end JsProof.Test262.RegExpFlagError
