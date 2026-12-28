import ObjectRegExpContextExec
import ObjectRegExpEntry

/-! Dynamic RegExpExec on the context-sensitive engine. A lookup
of the real exec function exposes the match result as null or an
object. RegExpExec validates that result, preserving the entire
completion and the post-execution heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpContext.Entry
open Values (Text)
open RegExpUnit (Ops expose accept_exposed)

abbrev Slots := ObjectId → Option Rule
variable {S : Type}

def builtin (ops : Ops S) (slots : Slots) (h : Heap S) (i : ObjectId) (s : Text) :
    Option (Outcome S RegExpCore.AnswerId) :=
  match slots i with
  | none => some (.typeError,h)
  | some p => run ops p h i s

def invoke (ops : Ops S) (slots : Slots) (fn : ObjectId) (h : Heap S)
    (f self : Value) (argv : List Value) :=
  if f = .object fn then
    match self,argv with
    | .object i,[.primitive (.text s)] => expose (builtin ops slots h i s)
    | _,_ => none
  else ops.strings.conversion.call h f self argv

def dispatch (ops : Ops S) (slots : Slots) (fn : ObjectId) : RegExpExec.Ops S where
  getter := ops.getter
  setter := ops.setter
  fuel := ops.fuel
  builtin := builtin ops slots
  branded := fun _ i => (slots i).isSome
  strings := {ops.strings with conversion := {ops.strings.conversion with
    callable := fun h v => decide (v = .object fn) || ops.strings.conversion.callable h v
    call := invoke ops slots fn}}

theorem direct (ops : Ops S) (slots : Slots) (fn i : ObjectId) (s : Text) (h : Heap S) :
    RegExpExec.dispatch (dispatch ops slots fn) i s (.object fn) h = builtin ops slots h i s := by
  have callable : (dispatch ops slots fn).strings.conversion.callable h (.object fn) = true := by
    change (decide (Value.object fn = .object fn) || _) = true
    rw [decide_eq_true rfl];rfl
  have called : RegExpExec.call (dispatch ops slots fn) i s (.object fn) h =
      expose (builtin ops slots h i s) := by
    change invoke ops slots fn h (.object fn) (.object i) [.primitive (.text s)] = _
    rw [invoke,ite_eq_left rfl]
  rw [RegExpExec.dispatch,ite_eq_left callable,called,accept_exposed]

variable {ops : Ops S} {h t : Heap S} {slots : Slots}

theorem dynamic (lookup : RegExpExec.Read (dispatch ops slots fn) h i RegExpExec.execKey
    (.normal (.object fn),t)) (slot : slots i = some p) :
    RegExpExec.run (dispatch ops slots fn) h i s = run ops p t i s := by
  rw [RegExpExec.run,RegExpExec.read_iff.mpr lookup]
  change RegExpExec.dispatch _ _ _ _ _ = _
  rw [direct,builtin,slot]

theorem executes (lookup : RegExpExec.Read (dispatch ops slots fn) h i RegExpExec.execKey
    (.normal (.object fn),t)) (slot : slots i = some p) :
    RegExpExec.Executes (dispatch ops slots fn) h i s out ↔ Executed ops p t i s out := by
  rw [← RegExpExec.run_iff,dynamic lookup slot,run_iff]

end JsProof.Objects.RegExpContext.Entry
