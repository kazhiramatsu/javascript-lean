import ObjectRegExpReplaceInput

/-! ECMA-262 (2025) §22.2.6.11. Perform the receiver check, subject
conversion, replacement preparation and flags conversion in order.
Only a successful complete scan can enter the rendering operation. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpReplace
open Values (Text)
open RegExpMatches (Ops)
open Outcome (after Follows)

variable {S : Type} {ops : Ops S} {render : Renderer S} {h : Heap S} {s : Text}

def inspect (ops : Ops S) (render : Renderer S) (i : ObjectId) (s : Text)
    (mode : Mode) (h : Heap S) :=
  after (RegExpFlags.access ops.exec.getter ops.flagsGetter ops.exec.fuel h i
      Strings.Protocol.flags) fun v t =>
    after (Strings.toText ops.exec.strings t v) (gather ops render i s mode)

def Inspected (ops : Ops S) (render : Renderer S) (i : ObjectId) (s : Text)
    (mode : Mode) (h : Heap S) :=
  Follows (RegExpFlags.Accessed ops.exec.getter ops.flagsGetter ops.exec.fuel h i
      Strings.Protocol.flags) fun v t =>
    Follows (Strings.Coerced ops.exec.strings t v .string ops.exec.strings.codec.asText)
      (Gathered ops render i s mode)

theorem inspect_iff : inspect ops render i s mode h = some out ↔
    Inspected ops render i s mode h out :=
  Outcome.after_iff (fun _ => RegExpFlags.access_iff) fun _ _ =>
    Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => gather_iff

def run (ops : Ops S) (render : Renderer S) (h : Heap S) (receiver arg replacement : Value) :
    Option (Outcome S Value) :=
  match receiver with
  | .object i => after (Strings.toText ops.exec.strings h arg) fun s u =>
      after (prepare ops u replacement) (inspect ops render i s)
  | _ => some (.typeError,h)

def Executed (ops : Ops S) (render : Renderer S) (h : Heap S) (receiver arg replacement : Value)
    (out : Outcome S Value) : Prop :=
  match receiver with
  | .object i =>
    Follows (Strings.Coerced ops.exec.strings h arg .string ops.exec.strings.codec.asText)
      (fun s u => Follows (Prepared ops u replacement) (Inspected ops render i s)) out
  | _ => (Completion.typeError,h) = out

theorem run_iff : run ops render h v arg replacement = some out ↔
    Executed ops render h v arg replacement out := by
  cases v with
  | symbol | primitive => exact ⟨Option.some.inj,congrArg some⟩
  | object => exact Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ =>
      Outcome.after_iff (fun _ => prepare_iff) fun _ _ => inspect_iff

theorem unique (left : Executed ops render h v arg replacement x)
    (right : Executed ops render h v arg replacement y) :
    x = y := Option.some.inj ((run_iff.mpr left).symm.trans (run_iff.mpr right))

theorem first_failure (fail : Strings.Coerced ops.exec.strings h arg .string
    ops.exec.strings.codec.asText (.throwValue e,t)) :
    run ops render h (.object i) arg replacement = some (.throwValue e,t) :=
  run_iff.mpr (.thrown fail)

theorem second_failure (ok : Strings.Coerced ops.exec.strings h arg .string
    ops.exec.strings.codec.asText (.normal s,t)) (fail : Prepared ops t replacement (.throwValue e,u)) :
    run ops render h (.object i) arg replacement = some (.throwValue e,u) :=
  run_iff.mpr (.normal ok (.thrown fail))

end JsProof.Objects.RegExpReplace
