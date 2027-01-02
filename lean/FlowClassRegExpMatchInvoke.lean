import FlowClassRegExpMatchLoop
import FlowClassRegExpFlagsAccess

/-! Symbol.match returns the actual exec result on the single path. The global path first writes +0, then builds a distinct result array. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.MatchSchedule
open Objects
open Values (Text)
open ObjectEffect (Code next)
open Effect (Implements)
open PatternProtocol (Models Methods)
open ReplacementSchedule (proceed get get_iff write write_iff)
open ReplacementSchedule (advance advance_iff)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {lib : RegExpMatches.Ops S}
open RegExpExec (Request)
open OrdinaryAccess (Dispatcher Dispatches)
variable {set : Dispatcher S Q R}

def choose (m : Methods S Q R) (set : Dispatcher S Q R) (lib : RegExpMatches.Ops S)
    (i : ObjectId) (s f : Text) : Code S Q R Objects.Value :=
  let q := RegExpMatches.request i s f
  if q.global then next (write set lib.exec i RegExpQuery.zero ()) fun _ =>
    collect m set lib.exec q lib.arrayPrototype (lib.budget s)
  else next (PatternProtocol.run m lib.exec i s) fun a => .done (.normal (RegExpUnit.external a))

theorem choose_iff (ok : Models sys m lib.exec) (store : Dispatches sys set lib.exec.setter) (i s f) :
    Implements sys (choose m set lib i s f) (RegExpMatches.choose lib i s f) := by
  intro h out t
  dsimp only [choose,RegExpMatches.choose]
  cases (RegExpMatches.request i s f).global with
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact proceed (write_iff store i RegExpQuery.zero ())
      (g := fun _ => RegExpMatches.collect lib.exec (RegExpMatches.request i s f)
        lib.arrayPrototype (lib.budget s))
      (fun _ => collect_iff ok store _ _ _)
  | false =>
    rw [ite_eq_right (by decide),ite_eq_right (by decide)]
    exact proceed (PatternProtocol.run_iff ok i s)
      (g := fun a h => some (Objects.Completion.normal (RegExpUnit.external a),h))
      (fun _ => Implements.done _)

def flags (m : Methods S Q R) (set : Dispatcher S Q R) (lib : RegExpMatches.Ops S)
    (i : ObjectId) (s : Text) :=
  next (FlagSchedule.access m.getter lib.flagsGetter lib.exec.fuel i Strings.Protocol.flags)
    fun v => next (PatternActions.text m.conversion lib.exec.strings v) (choose m set lib i s)

theorem flags_iff (ok : Models sys m lib.exec) (store : Dispatches sys set lib.exec.setter) (i s) :
    Implements sys (flags m set lib i s) (RegExpMatches.flags lib i s) := by
  intro h out t
  rw [flags,RegExpMatches.flags]
  refine proceed (FlagSchedule.access_iff ok.getter lib.flagsGetter lib.exec.fuel i _) ?_
  intro v
  exact proceed (PatternActions.text_iff (ops := lib.exec.strings) ok.conversion v)
    (choose_iff ok store i s)

def invoke (m : Methods S Q R) (set : Dispatcher S Q R) (lib : RegExpMatches.Ops S)
    (receiver arg : Objects.Value) : Code S Q R Objects.Value :=
  match receiver with
  | .object i => next (PatternActions.text m.conversion lib.exec.strings arg) (flags m set lib i)
  | _ => .done .typeError

theorem invoked (ok : Models sys m lib.exec) (store : Dispatches sys set lib.exec.setter)
    {receiver arg h out t} :
    Runs sys (invoke m set lib receiver arg) h out t ↔
      RegExpMatches.Executed lib h receiver arg (out,t) := by
  rw [← RegExpMatches.run_iff]
  cases receiver with
  | object i =>
    rw [invoke,RegExpMatches.run]
    exact proceed (PatternActions.text_iff (ops := lib.exec.strings) ok.conversion arg)
      (flags_iff ok store i)
  | _ => exact Implements.done _

end JsProof.Flow.MatchSchedule
