import FlowClassRegExpReject

/-! Fresh allocation, prototype resolution and the test for a RegExp
    argument are separate operations. A primitive cannot be a RegExp.
    The syntax error is a throw, not a failure of the evaluator. -/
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

def enter (judge : Verdict) (x : Input) (v : V) : Code (Objects.Completion V) :=
  if v = .object ops.proto then
    (allocate (raw ops.proto)).bind fun _ => install judge x
  else .blocked "missing intrinsic prototype"

theorem enter_effect (judge x v h) :
    effect (enter judge x v) h = RegExpSyntaxError.enter ops judge syntaxPrototype x v h := by
  rw [enter,RegExpSyntaxError.enter]
  split
  · rw [sequence]
    exact effect_of_implements (install_iff judge x) (h.allocate (raw ops.proto)).2
  · rfl

def dispatch {S : Type} (getter : Calls S) : Flow.OrdinaryAccess.Dispatcher S Empty Empty :=
  fun id receiver args => emit (getter id receiver args)

theorem dispatched {S : Type} (getter : Calls S) :
    Flow.OrdinaryAccess.Dispatches machine (dispatch getter) getter := by
  intro id receiver args h out t
  exact Flow.Linear.runs_iff

def prototype :=
  Flow.OrdinaryAccess.get (dispatch ops.getter) ops.ctor protoKey (.object ops.ctor) ops.fuel

def call (judge : Verdict) (x : Input) : Code (Objects.Completion V) :=
  (Flow.ObjectEffect.lift (fun h => ops.strings.isRegExp h x.value)).bind fun
    | .normal false => next prototype (enter judge x)
    | _ => .blocked "expected primitive regular expression pattern"

theorem call_iff (judge x) : Implements machine (call judge x)
    (RegExpSyntaxError.run ops judge syntaxPrototype x) := by
  intro h out t
  have prim : ops.strings.isRegExp h x.value = some (.normal false,h) := rfl
  rw [call,Flow.Linear.runs_iff,sequence,Flow.ObjectEffect.lift,Flow.Linear.action,
    RegExpSyntaxError.run,prim]
  change effect (next prototype (enter judge x)) h = some (out,t) ↔
    Outcome.after (Objects.get ops.getter h ops.ctor protoKey (.object ops.ctor) ops.fuel)
      (RegExpSyntaxError.enter ops judge syntaxPrototype x) = some (out,t)
  rw [← Flow.Linear.runs_iff]
  refine chain (first := prototype) (k := enter judge x)
    (f := fun t => Objects.get ops.getter t ops.ctor protoKey (.object ops.ctor) ops.fuel)
    (g := RegExpSyntaxError.enter ops judge syntaxPrototype x) ?_ ?_
  · exact Flow.OrdinaryAccess.get_iff (dispatched ops.getter) _ _ _ _
  · intro v u result w
    rw [Flow.Linear.runs_iff,enter_effect]

def recognized (judge : Verdict) (x : Input) :=
  (Strings.allowed x.pattern && Strings.allowed x.code) && judge x.pattern x.code

def failure : Objects.Completion V := .throwValue (.object raised.1)

theorem call_effect (judge x) : effect (call judge x) initial =
    if recognized judge x then some (failure,raised.2) else none := by
  have primitive : ops.strings.isRegExp initial x.value = some (.normal false,initial) := rfl
  rw [effect_of_implements (call_iff judge x),RegExpSyntaxError.run,primitive]
  change Outcome.after (Objects.get ops.getter initial ops.ctor protoKey (.object ops.ctor) ops.fuel)
    (RegExpSyntaxError.enter ops judge syntaxPrototype x) = _
  rw [Objects.get_iff.mp installed.2.2.2]
  change RegExpSyntaxError.enter ops judge syntaxPrototype x (.object ops.proto) initial = _
  rw [RegExpSyntaxError.enter,ite_eq_left rfl]
  change Outcome.after (RegExpConstructor.convert ops pending (.primitive (.text x.pattern)))
      (fun s u => Outcome.after (RegExpConstructor.convert ops u x.options)
        (RegExpSyntaxError.validate judge syntaxPrototype s)) = _
  rw [← literal_eq,literal_effect,recognized]
  cases Strings.allowed x.pattern
  · rfl
  change Outcome.after (RegExpConstructor.convert ops pending x.options)
    (RegExpSyntaxError.validate judge syntaxPrototype x.pattern) = _
  rw [← option_eq,option_effect]
  cases Strings.allowed x.code
  · rfl
  change RegExpSyntaxError.validate judge syntaxPrototype x.pattern x.code pending = _
  rw [RegExpSyntaxError.validate]
  cases judge x.pattern x.code <;> rfl

end JsProof.Test262.RegExpInvalid.ErrorFlow
