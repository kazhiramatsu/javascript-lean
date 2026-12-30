import Test262RegExpExecOrderControl

/-! One script, one evolving heap. Temporary unbranded receiver
expressions use the untouched prelude and do not escape. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpExecOrder
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor builtinExec)
open RegExpInstanceStorage (Active natValue)
open RegExpExecMatrix (Signed mark marked boolean)
open RegExpClosures (localVar)

inductive Command where
  | reject (r : BadReceiver)
  | literal (pat : String)
  | setMark (b : Bool)
  | sawMark (b : Bool)
  | save (b : Body)
  | attach (save : Bool) (b : Body)
  | blocked
  | write (arg : Operand)
  | read (arg : Operand)
  | direct (call : Invocation)
  | inspect (arg : Argument) (exp : Expected)
  deriving Lean.ToExpr

def hold (s : Frame) (b : Body) (save : Bool) :=
  let (i,t) := install s b
  if save then {t with saved := some i} else t

def action (f : Frame) : Command → Option Frame
  | .reject r => if checkBrand r then some f else none
  | .literal pat => literal f pat
  | .setMark b => some {f with heap := mark f.heap b}
  | .sawMark b => if localVar f.heap "called" = some (boolean b) then some f else none
  | .save b => some (remember f b)
  | .attach save b => write (hold f b save) (.object (install f b).1)
  | .blocked => write (blocked f).2 (.object (blocked f).1)
  | .write arg => (arg.value f).bind (write f)
  | .read arg => do
    let a ← f.current
    let v ← arg.value f
    if (Lookup.mk a.id lastKey v).check f.heap then some f else none
  | .direct cmd => f.current.bind fun a => direct f a cmd
  | .inspect arg e => f.current.bind fun a => observe f a arg e

inductive Action (f : Frame) : Command → Frame → Prop where
  | reject : Rejected r → Action f (.reject r) f
  | literal {g : Frame} : RegExpInstanceStorage.Created f.core (.literal pat) g.core → g.hooks = f.hooks →
      Action f (.literal pat) g
  | setMark : marked (mark f.heap b) b → Action f (.setMark b) {f with heap := mark f.heap b}
  | sawMark : marked f.heap b → Action f (.sawMark b) f
  | save : Installed f b (install f b).1 (install f b).2 → Action f (.save b) (remember f b)
  | attach : Installed f b (install f b).1 (install f b).2 →
      Wrote (hold f b save) (.object (install f b).1) g → Action f (.attach save b) g
  | blocked : Wrote (RegExpExecOrder.blocked f).2 (.object (RegExpExecOrder.blocked f).1) g →
      Action f .blocked g
  | write {arg : Operand} : arg.value f = some v → Wrote f v g → Action f (.write arg) g
  | read {arg : Operand} : f.current = some a → arg.value f = some v → (Lookup.mk a.id lastKey v).Read f.heap →
      Action f (.read arg) f
  | direct : f.current = some a → Directed f a cmd g → Action f (.direct cmd) g
  | inspect : f.current = some a → Observed f a arg e g → Action f (.inspect arg e) g

theorem performed (ok : action f cmd = some g) : Action f cmd g := by
  cases cmd with
  | reject =>
    rw [action] at ok
    split at ok
    next yes => cases ok; exact .reject (rejected yes)
    next => cases ok
  | literal => exact .literal (allocated ok).1 (allocated ok).2
  | setMark => cases ok;exact .setMark (RegExpExecMatrix.set_mark _ _)
  | sawMark =>
    rw [action] at ok
    split at ok
    next yes => cases ok; exact .sawMark yes
    next => cases ok
  | save => cases ok; exact .save (installed_body _ _)
  | attach => exact .attach (installed_body _ _) (wrote ok)
  | blocked => exact .blocked (wrote ok)
  | write =>
    obtain ⟨_,yes,rest⟩ := Assign.bind_some_iff.mp ok
    exact .write yes (wrote rest)
  | read =>
    obtain ⟨_,act,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,yes,done⟩ := Assign.bind_some_iff.mp rest
    split at done
    next seen => cases done;exact .read act yes (Lookup.read seen)
    next => cases done
  | direct =>
    obtain ⟨_,act,rest⟩ := Assign.bind_some_iff.mp ok
    exact .direct act (directed rest)
  | inspect =>
    obtain ⟨_,act,rest⟩ := Assign.bind_some_iff.mp ok
    exact .inspect act (observed rest)

def run (f : Frame) : List Command → Option Frame
  | [] => some f
  | c::cs => do run (← action f c) cs

inductive Runs : Frame → List Command → Frame → Prop
  | done : Runs f [] f
  | more : Action f c g → Runs g cs t → Runs f (c::cs) t

theorem ran (ok : run f cs = some t) : Runs f cs t := by
  induction cs generalizing f with
  | nil => cases ok; exact .done
  | cons c cs ih =>
    obtain ⟨_,yes,more⟩ := Assign.bind_some_iff.mp ok
    exact .more (performed yes) (ih more)

end JsProof.Test262.RegExpExecOrder
