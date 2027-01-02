import FlowClassRegExpPaintAfter
import FlowClassRegExpFlagsAccess

/-! RegExp.prototype[@@replace]. The receiver check precedes input coercion. Read flags only after preparing the replacement on the updated heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ReplacementSchedule
open Objects
open Values (Text)
open ObjectEffect (Code next)
open Effect (Implements)
open PatternProtocol (Models Methods)
open RegExpReplace (Capture Captures Material)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {lib : RegExpMatches.Ops S}
open RegExpExec (Request)
open OrdinaryAccess (Dispatcher Dispatches)
variable {set : Dispatcher S Q R}
open RegExpReplace (Mode Boxer Results)

def prepare (m : Methods S Q R) (lib : RegExpMatches.Ops S) (v : Objects.Value) :
    Code S Q R Mode := .read fun h =>
  if m.conversion.callable h v then .done (.normal (.function v))
  else next (PatternActions.text m.conversion lib.exec.strings v) fun t =>
    .done (.normal (.template t))

theorem prepare_iff (ok : Models sys m lib.exec) (v) :
    Implements sys (prepare m lib v) (fun h => RegExpReplace.prepare lib h v) := by
  intro h out t
  dsimp only
  rw [prepare,Runs.read_iff,RegExpReplace.prepare,RegExpReplace.callable,ok.conversion.callable]
  cases lib.exec.strings.conversion.callable h v with
  | true => exact Implements.done _
  | false =>
    rw [ite_eq_right (by decide),ite_eq_right (by decide)]
    refine proceed (PatternActions.text_iff (ops := lib.exec.strings) ok.conversion v) ?_
    exact fun _ => Implements.done _

def inspect (m : Methods S Q R) (set : Dispatcher S Q R) (lib : RegExpMatches.Ops S)
    (box : Boxer S) (bound i : Nat) (s : Text) (mode : Mode) :=
  next (FlagSchedule.access m.getter lib.flagsGetter lib.exec.fuel i Strings.Protocol.flags)
    fun value => next (PatternActions.text m.conversion lib.exec.strings value)
      (gather m set lib box bound i s mode)

theorem inspect_iff (ok : Models sys m lib.exec) (store : Dispatches sys set lib.exec.setter)
    (box bound i s mode) :
    Implements sys (inspect m set lib box bound i s mode)
      (RegExpReplace.inspect lib (RegExpReplace.render lib.exec box bound) i s mode) := by
  intro h out t
  rw [inspect,RegExpReplace.inspect]
  refine proceed (FlagSchedule.access_iff ok.getter lib.flagsGetter lib.exec.fuel i _) ?_
  intro value
  exact proceed (PatternActions.text_iff (ops := lib.exec.strings) ok.conversion value)
    (gather_iff ok store box bound i s mode)

def replace (m : Methods S Q R) (set : Dispatcher S Q R) (lib : RegExpMatches.Ops S)
    (box : Boxer S) (bound : Nat) (receiver arg repl : Objects.Value) : Code S Q R Objects.Value :=
  match receiver with
  | .object i => next (PatternActions.text m.conversion lib.exec.strings arg) fun s =>
    next (prepare m lib repl) (inspect m set lib box bound i s)
  | _ => .done .typeError

theorem replace_iff (ok : Models sys m lib.exec) (store : Dispatches sys set lib.exec.setter)
    (box bound receiver arg repl) :
    Implements sys (replace m set lib box bound receiver arg repl)
      (fun h => RegExpReplace.run lib (RegExpReplace.render lib.exec box bound) h receiver arg repl) := by
  cases receiver with
  | object i =>
    intro h out t
    dsimp only [replace,RegExpReplace.run]
    refine proceed (PatternActions.text_iff (ops := lib.exec.strings) ok.conversion arg) ?_
    intro s
    exact proceed (prepare_iff ok repl) (inspect_iff ok store box bound i s)
  | _ => exact Implements.done _

theorem executed (ok : Models sys m lib.exec) (store : Dispatches sys set lib.exec.setter)
    {box bound receiver arg repl h out t} :
    Runs sys (replace m set lib box bound receiver arg repl) h out t ↔
    RegExpReplace.Executed lib (RegExpReplace.render lib.exec box bound) h receiver arg repl (out,t) :=
  (replace_iff ok store box bound receiver arg repl).trans RegExpReplace.run_iff

end JsProof.Flow.ReplacementSchedule
