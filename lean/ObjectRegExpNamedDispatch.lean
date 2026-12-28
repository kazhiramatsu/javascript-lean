import ObjectRegExpNamedRun

/-! Parametric intrinsic RegExp.prototype.exec. The same interface
supports code-unit patterns, Unicode patterns and context-sensitive
named matchers. Dynamic dispatch still uses the actual receiver's
slot. A callable other than the intrinsic uses the caller's hook. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpDynamic
open Values (Text)
open Outcome (after Follows)
open RegExpUnit (Ops expose accept_exposed test)

open RegExpCore (AnswerId)
abbrev Slots (A : Type) := ObjectId → Option A
abbrev Apply (S A : Type) := Ops S → A → Heap S → ObjectId → Text → Option (Outcome S AnswerId)

variable {S A : Type} (run : Apply S A)

def builtin (ops : Ops S) (slots : Slots A) (h : Heap S) (i : ObjectId) (s : Text) :=
  match slots i with
  | some c => run ops c h i s
  | none => some (.typeError,h)

def invoke (ops : Ops S) (slots : Slots A) (fn : ObjectId) (h : Heap S)
    (method receiver : Value) (args : List Value) :=
  if method = .object fn then
    match receiver,args with
    | .object i,[.primitive (.text s)] => expose (builtin run ops slots h i s)
    | _,_ => none
  else ops.strings.conversion.call h method receiver args

def dispatch (ops : Ops S) (slots : Slots A) (fn : ObjectId) : RegExpExec.Ops S where
  getter := ops.getter
  setter := ops.setter
  fuel := ops.fuel
  branded := fun _ i => (slots i).isSome
  builtin := builtin run ops slots
  strings := {ops.strings with conversion := {ops.strings.conversion with
    callable := fun h v => decide (v = .object fn) || ops.strings.conversion.callable h v
    call := invoke run ops slots fn}}

variable {ops : Ops S} {slots : Slots A} {h : Heap S} {i fn : ObjectId} {s : Text}

theorem direct (ops : Ops S) (slots : Slots A) (fn i : ObjectId) (s : Text) (h : Heap S) :
    RegExpExec.dispatch (dispatch run ops slots fn) i s (.object fn) h = builtin run ops slots h i s := by
  have callable : (dispatch run ops slots fn).strings.conversion.callable h (.object fn) = true := by
    change (decide (Value.object fn = .object fn) || _) = true
    rw [decide_eq_true rfl];rfl
  have called : RegExpExec.call (dispatch run ops slots fn) i s (.object fn) h =
      expose (builtin run ops slots h i s) := by
    change invoke run ops slots fn h (.object fn) (.object i) [.primitive (.text s)] = _
    rw [invoke,ite_eq_left rfl]
  rw [RegExpExec.dispatch,ite_eq_left callable,called,accept_exposed]

theorem dynamic (lookup : RegExpExec.Read (dispatch run ops slots fn) h i RegExpExec.execKey
      (.normal (.object fn),t)) (slot : slots i = some c) :
    RegExpExec.run (dispatch run ops slots fn) h i s = run ops c t i s := by
  rw [RegExpExec.run,RegExpExec.read_iff.mpr lookup]
  change RegExpExec.dispatch _ _ _ _ _ = _
  rw [direct,builtin,slot]

def exec (ops : Ops S) (slots : Slots A) (h : Heap S) (receiver arg : Value) :
    Option (Outcome S AnswerId) :=
  match receiver with
  | .object i =>
    match slots i with
    | some c => after (Strings.toText ops.strings h arg) fun text t => run ops c t i text
    | none => some (.typeError,h)
  | _ => some (.typeError,h)

theorem unbranded (slot : slots i = none) (ops : Ops S) (h : Heap S) (arg : Value) :
    exec run ops slots h (.object i) arg = some (.typeError,h) := by rw [exec,slot]

theorem intrinsic (slot : slots i = some c) :
    exec run ops slots h (.object i) arg =
      after (Strings.toText ops.strings h arg) (fun text t => run ops c t i text) := by
  rw [exec,slot]

theorem test_agrees (valid : Text.Representable s) (slot : slots i = some c)
    (lookup : RegExpExec.Read (dispatch run ops slots fn) h i RegExpExec.execKey
      (.normal (.object fn),h)) :
    test (dispatch run ops slots fn) h (.object i) (Strings.Composition.text s) =
      after (exec run ops slots h (.object i) (Strings.Composition.text s))
        fun answer t => some (.normal answer.isSome,t) := by
  rw [test,exec,slot,Strings.Composition.as_text valid,Strings.Composition.as_text valid]
  dsimp only [after,Bind.bind,Option.bind,Outcome.bind]
  rw [dynamic run lookup slot]

end JsProof.Objects.RegExpDynamic
