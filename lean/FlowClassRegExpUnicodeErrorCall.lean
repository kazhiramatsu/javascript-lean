import FlowClassRegExpCatch
import Test262RegExpUnicodeError

/-! Keep the same realm across calls. Only the intrinsic constructor's
    prototype read is needed to identify both allocation sites. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeError.ErrorFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open RegExpInvalid (ops regexpName syntaxName syntaxPrototype)
open RegExpInvalid.ErrorFlow (call call_iff recognized literal_eq option_eq literal_effect option_effect)
open RegExpFault (Input)
open RegExpStrict (invalid)

def raised (h : World) : Objects.Completion V := .throwValue (.object (next h).1)

theorem calls {h : World}
    (hab : Get ops.getter h ops.ctor RegExpConstructor.protoKey (.object ops.ctor) ops.fuel
      (.normal (.object ops.proto),h)) (judge x) :
    effect (call judge x) h =
      if recognized judge x then some (raised h,(next h).2) else none := by
  have primitive : ops.strings.isRegExp h x.value = some (.normal false,h) := rfl
  rw [Flow.Linear.effect_of_implements (call_iff judge x),RegExpSyntaxError.run,primitive]
  change Outcome.after (Objects.get ops.getter h ops.ctor RegExpConstructor.protoKey
    (.object ops.ctor) ops.fuel) (RegExpSyntaxError.enter ops judge syntaxPrototype x) = _
  rw [Objects.get_iff.mp hab]
  change RegExpSyntaxError.enter ops judge syntaxPrototype x (.object ops.proto) h = _
  rw [RegExpSyntaxError.enter,ite_eq_left rfl]
  change Outcome.after (RegExpConstructor.convert ops (prior h) (.primitive (.text x.pattern)))
      (fun s u => Outcome.after (RegExpConstructor.convert ops u x.options)
        (RegExpSyntaxError.validate judge syntaxPrototype s)) = _
  rw [← literal_eq,literal_effect,recognized]
  cases Strings.allowed x.pattern
  · rfl
  change Outcome.after (RegExpConstructor.convert ops (prior h) x.options)
    (RegExpSyntaxError.validate judge syntaxPrototype x.pattern) = _
  rw [← option_eq,option_effect]
  cases Strings.allowed x.code
  · rfl
  change RegExpSyntaxError.validate judge syntaxPrototype x.pattern x.code (prior h) = _
  rw [RegExpSyntaxError.validate]
  cases judge x.pattern x.code <;> rfl

def attempt (x : Input) : Code (Objects.Completion V) :=
  (path [syntaxName,regexpName]).bind fun _ => call invalid x

theorem attempt_iff {h x out t} (known : Extends h) :
    Runs machine (attempt x) h out t ↔ Step h x ∧ out = raised h ∧ t = (next h).2 := by
  have found := names known
  rw [Flow.Linear.runs_iff,attempt,Flow.Linear.sequence,path_effect,
    ite_eq_left (resolves.mpr (.cons found.1 (.cons found.2 .nil)))]
  change effect (call invalid x) h = _ ↔ _
  constructor
  · rw [calls (proto known)]
    cases ok : recognized invalid x with
    | false => intro no; cases no
    | true => intro one; cases one; exact ⟨step known ok,rfl,rfl⟩
  rintro ⟨ok,rfl,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,done⟩ := ok.throws
  exact Flow.Linear.runs_iff.mp ((call_iff invalid x).mpr done)

end JsProof.Test262.RegExpUnicodeError.ErrorFlow
