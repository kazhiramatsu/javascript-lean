import FlowClassRegExpAccess
import FlowClassStringConvert
import FlowClassLineage
import ObjectRegExpSyntaxError
import Test262RegExpInvalid

/-! A RegExp allocation is visible before pattern conversion. The
    SyntaxError value exists only if both primitive conversions succeed
    and the selected independent grammar rejects their actual results. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpInvalid.ErrorFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (Confirms expectTrue effect_of_implements)
open RegExpMatch.AccessFlow (check_effect path path_effect resolves)
open RegExpConstructor (protoKey raw)
open RegExpSyntaxError (Verdict)
open RegExpFault (Input fault)
open StringScripts.StringFlow (allocate)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)

def literal (s : Text) : Code (Objects.Completion Text) :=
  .read fun _ => Flow.PatternActions.codec ops.strings.codec.asText (.primitive (.text s))

def option : Option Text → Code (Objects.Completion Text)
  | none => .done (.normal [])
  | some s => literal s

theorem literal_effect (s h) :
    effect (literal s) h = if Strings.allowed s then some (.normal s,h) else none := by
  change effect (Flow.PatternActions.codec ops.strings.codec.asText
    (.primitive (.text s))) h = _
  rw [Flow.PatternActions.codec,Strings.Codec.asText,Strings.Codec.render]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  cases Strings.allowed s <;> rfl

theorem literal_eq (s h) :
    effect (literal s) h =
      RegExpConstructor.convert ops h (.primitive (.text s)) := by
  change effect _ _ = (ops.strings.codec.asText (.primitive (.text s))).map
    (fun out => (out,h))
  exact effect_of_implements (Flow.PatternActions.codec_iff _ _) h

theorem option_eq (x : Input) (h) :
    effect (option x.flags) h = RegExpConstructor.convert ops h x.options := by
  rcases x with ⟨s,(_|f)⟩
  · rfl
  · exact literal_eq f h

theorem option_effect (x : Input) (h) :
    effect (option x.flags) h = if Strings.allowed x.code then some (.normal x.code,h) else none := by
  rcases x with ⟨s,(_|f)⟩
  · rfl
  · exact literal_effect f h

def validate (judge : Verdict) (s f : Text) : Code (Objects.Completion V) :=
  .read fun _ => insist (judge s f) <|
    (allocate (fault syntaxPrototype)).bind fun i => .done (.throwValue (.object i))

theorem validate_effect (judge s f h) :
    effect (validate judge s f) h = RegExpSyntaxError.validate judge syntaxPrototype s f h := by
  rw [validate,effect,RegExpSyntaxError.validate]
  cases judge s f <;> rfl

def install (judge : Verdict) (x : Input) : Code (Objects.Completion V) :=
  next (literal x.pattern) fun s => next (option x.flags) (validate judge s)

theorem install_iff (judge x) : Implements machine (install judge x) fun h =>
    Outcome.after (RegExpConstructor.convert ops h x.value) fun s t =>
      Outcome.after (RegExpConstructor.convert ops t x.options)
        (RegExpSyntaxError.validate judge syntaxPrototype s) := by
  refine chain (first := literal x.pattern) (f := fun h => RegExpConstructor.convert ops h x.value)
    (k := fun s => next (option x.flags) (validate judge s))
    (g := fun s t => Outcome.after (RegExpConstructor.convert ops t x.options)
      (RegExpSyntaxError.validate judge syntaxPrototype s)) ?_ ?_
  · intro h out t
    rw [Flow.Linear.runs_iff,literal_eq]
    exact Iff.rfl
  intro s
  refine chain (first := option x.flags) (f := fun h => RegExpConstructor.convert ops h x.options)
    (k := validate judge s)
    (g := RegExpSyntaxError.validate judge syntaxPrototype s) ?_ ?_
  · intro h out t
    rw [Flow.Linear.runs_iff,option_eq]
  · intro f h out t
    rw [Flow.Linear.runs_iff,validate_effect]

end JsProof.Test262.RegExpInvalid.ErrorFlow
