import ObjectRegExpReload
import ObjectRegExpEntry

/-! Dynamic lookup of intrinsic exec. Dispatch receives the same
RegExp and the same text. The engine handles the single execution
selected by the *outer* non-global flags. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpReload
open Values (Number Text)
open RegExpRecompile (Memory Slots)
open RegExpCore (commit Committed AnswerId supported commit_iff)
open RegExpExec (lastKey)
open RegExpContext (Rule search_iff)
open RegExpUnit (expose accept_exposed)
variable {α S : Type}

def invoke (e : Engine α S) (m : Memory α S) (fn : ObjectId) (h : Heap S)
    (method receiver : Value) (args : List Value) : Option (Outcome S Value) :=
  if method = .object fn then
    match receiver,args with
    | .object i,[.primitive (.text s)] => expose (run e {m with heap := h} i s)
    | _,_ => none
  else e.io.strings.conversion.call h method receiver args

def dispatch (e : Engine α S) (m : Memory α S) (fn : ObjectId) : RegExpExec.Ops S where
  getter := e.io.getter
  setter := e.io.setter
  fuel := e.io.fuel
  branded := fun _ i => (m.slots i).isSome
  builtin := fun h i s => run e {m with heap := h} i s
  strings := {e.io.strings with conversion := {e.io.strings.conversion with
    callable := fun h v => decide (v = .object fn) || e.io.strings.conversion.callable h v
    call := invoke e m fn}}

variable {e : Engine α S} {m : Memory α S} {fn i : ObjectId} {s : Text}

theorem direct (e : Engine α S) (m : Memory α S) (fn i : ObjectId) (s : Text) (h : Heap S) :
    RegExpExec.dispatch (dispatch e m fn) i s (.object fn) h =
      run e {m with heap := h} i s := by
  have callable : (dispatch e m fn).strings.conversion.callable h (.object fn) = true := by
    change (decide (Value.object fn = .object fn) || _) = true
    rw [decide_eq_true rfl]; rfl
  have called : RegExpExec.call (dispatch e m fn) i s (.object fn) h =
      expose (run e {m with heap := h} i s) := by
    change invoke e m fn h (.object fn) (.object i) [.primitive (.text s)] = _
    rw [invoke,ite_eq_left rfl]
  rw [RegExpExec.dispatch,ite_eq_left callable,called,accept_exposed]

theorem dynamic (read : RegExpExec.Read (dispatch e m fn) m.heap i RegExpExec.execKey
    (.normal (.object fn),m.heap)) :
    RegExpExec.Executes (dispatch e m fn) m.heap i s out ↔ Ran e m i s out := by
  rw [← RegExpExec.run_iff,← run_iff,RegExpExec.run,RegExpExec.read_iff.mpr read]
  change RegExpExec.dispatch (dispatch e m fn) i s (.object fn) m.heap = some out ↔ _
  rw [direct]

end JsProof.Objects.RegExpReload
