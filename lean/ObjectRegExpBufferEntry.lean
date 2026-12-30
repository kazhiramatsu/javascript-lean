import ObjectRegExpBufferRun

/-! Specialize the existing Unicode dispatch to the buffer grammar.
When the lookup returns the actual intrinsic, test observes the same
lastIndex effects as exec and returns whether the answer is non-null.
Both routes preserve abrupt completion and any committed effects. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpBuffer
open Values (Text)
open Outcome (after Follows)
open RegExpUnit (Ops expose accept_exposed test)

open RegExpCore (AnswerId)

abbrev Slots := ObjectId → Option Rule
variable {S : Type}

def builtin (ops : Ops S) (slots : Slots) (h : Heap S) (i : ObjectId) (s : Text) :=
  match slots i with
  | some c => run .ecma2025 ops c h i s
  | none => some (.typeError,h)

def invoke (ops : Ops S) (slots : Slots) (fn : ObjectId) (h : Heap S)
    (method receiver : Value) (args : List Value) :=
  if method = .object fn then
    match receiver,args with
    | .object i,[.primitive (.text s)] => expose (builtin ops slots h i s)
    | _,_ => none
  else ops.strings.conversion.call h method receiver args

def dispatch (ops : Ops S) (slots : Slots) (fn : ObjectId) : RegExpExec.Ops S where
  getter := ops.getter
  setter := ops.setter
  fuel := ops.fuel
  branded := fun _ i => (slots i).isSome
  builtin := builtin ops slots
  strings := {ops.strings with conversion := {ops.strings.conversion with
    callable := fun h v => decide (v = .object fn) || ops.strings.conversion.callable h v
    call := invoke ops slots fn}}

variable {ops : Ops S} {slots : Slots} {h : Heap S} {i fn : ObjectId} {s : Text}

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

theorem dynamic (lookup : RegExpExec.Read (dispatch ops slots fn) h i RegExpExec.execKey
      (.normal (.object fn),t)) (slot : slots i = some c) :
    RegExpExec.run (dispatch ops slots fn) h i s = run .ecma2025 ops c t i s := by
  rw [RegExpExec.run,RegExpExec.read_iff.mpr lookup]
  change RegExpExec.dispatch _ _ _ _ _ = _
  rw [direct,builtin,slot]

def exec (ops : Ops S) (slots : Slots) (h : Heap S) (receiver arg : Value) :
    Option (Outcome S AnswerId) :=
  match receiver with
  | .object i =>
    match slots i with
    | some c => after (Strings.toText ops.strings h arg) fun text t => run .ecma2025 ops c t i text
    | none => some (.typeError,h)
  | _ => some (.typeError,h)

theorem unbranded (slot : slots i = none) (ops : Ops S) (h : Heap S) (arg : Value) :
    exec ops slots h (.object i) arg = some (.typeError,h) := by rw [exec,slot]

theorem exec_iff (slot : slots i = some c) :
    exec ops slots h (.object i) arg = some out ↔
      Follows (Strings.Coerced ops.strings h arg .string ops.strings.codec.asText)
        (fun text t => Executed .ecma2025 ops c t i text) out := by
  rw [exec,slot]
  exact Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => run_iff

theorem test_agrees (valid : Text.Representable s) (slot : slots i = some c)
    (lookup : RegExpExec.Read (dispatch ops slots fn) h i RegExpExec.execKey
      (.normal (.object fn),h)) :
    test (dispatch ops slots fn) h (.object i) (Strings.Composition.text s) =
      after (exec ops slots h (.object i) (Strings.Composition.text s))
        fun answer t => some (.normal answer.isSome,t) := by
  rw [test,exec,slot,Strings.Composition.as_text valid,Strings.Composition.as_text valid]
  dsimp only [after,Bind.bind,Option.bind,Outcome.bind]
  rw [dynamic lookup slot]

end JsProof.Objects.RegExpBuffer
