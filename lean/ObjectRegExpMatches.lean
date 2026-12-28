import ObjectRegExpMatchLoop
import ObjectRegExpCursorWrite
import ObjectRegExpFlagsAccess
import ObjectStringDispatch

/-! ECMA-262 (2025) §22.2.6.8. Check the receiver before coercing the
subject. Obtain the flags string once, then either return the actual
RegExpExec result or run the global collector. The strict initial write
is unconditional even when the previous cursor already equals +0. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpMatches
open Values (Text)
open RegExpExec (Request)
open RegExpQuery (strictWrite zero Written)
open Outcome (after Follows)

structure Ops (S : Type) where
  exec : RegExpExec.Ops S
  flagsGetter : ObjectId
  arrayPrototype : ObjectId
  budget : Text → Nat

variable {S : Type} {ops : Ops S} {h : Heap S} {i : ObjectId} {s f : Text}

def request (i : ObjectId) (s f : Text) : Request :=
  ⟨i,s,f.contains 103,f.contains 117 || f.contains 118⟩

def choose (ops : Ops S) (i : ObjectId) (s f : Text) (h : Heap S) :=
  let q := request i s f
  if q.global then
    after (strictWrite ops.exec h i zero) fun _ =>
      collect ops.exec q ops.arrayPrototype (ops.budget s)
  else RegExpUnit.expose (RegExpExec.run ops.exec h i s)

def Chosen (ops : Ops S) (i : ObjectId) (s f : Text) (h : Heap S) (out : Outcome S Value) :=
  let q := request i s f
  if q.global then
    Follows (Written ops.exec h i zero)
      (fun _ => Collected ops.exec q ops.arrayPrototype (ops.budget s)) out
  else
    Follows (RegExpExec.Executes ops.exec h i s)
      (fun v t destination => (Completion.normal (RegExpUnit.external v),t) = destination) out

theorem choose_iff : choose ops i s f h = some out ↔ Chosen ops i s f h out := by
  unfold choose Chosen
  dsimp only
  split
  · exact Outcome.after_iff (fun _ => RegExpQuery.strict_iff) fun _ _ => collect_iff
  · exact Outcome.after_iff (fun _ => RegExpExec.run_iff)
      fun _ _ => ⟨Option.some.inj,congrArg some⟩

theorem single (no : (request i s f).global = false)
    (ok : RegExpExec.Executes ops.exec h i s (.normal (some j),t)) :
    choose ops i s f h = some (.normal (.object j),t) := by
  apply choose_iff.mpr
  unfold Chosen
  dsimp only
  rw [no,ite_eq_right (by decide)]
  exact .normal ok rfl

theorem initial_failure (yes : (request i s f).global = true)
    (bad : Written ops.exec h i zero (.typeError,t)) :
    choose ops i s f h = some (.typeError,t) := by
  apply choose_iff.mpr
  unfold Chosen
  dsimp only
  rw [ite_eq_left yes]
  exact .typeError bad

def flags (ops : Ops S) (i : ObjectId) (s : Text) (h : Heap S) :=
  after (RegExpFlags.access ops.exec.getter ops.flagsGetter ops.exec.fuel h i
      Strings.Protocol.flags) fun v t =>
    after (Strings.toText ops.exec.strings t v) (choose ops i s)

def Flagged (ops : Ops S) (i : ObjectId) (s : Text) (h : Heap S) :=
  Follows (RegExpFlags.Accessed ops.exec.getter ops.flagsGetter ops.exec.fuel h i
      Strings.Protocol.flags) fun v t =>
    Follows (Strings.Coerced ops.exec.strings t v .string ops.exec.strings.codec.asText)
      (Chosen ops i s)

theorem flags_iff : flags ops i s h = some out ↔ Flagged ops i s h out :=
  Outcome.after_iff (fun _ => RegExpFlags.access_iff) fun _ _ =>
    Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => choose_iff

def run (ops : Ops S) (h : Heap S) (receiver arg : Value) : Option (Outcome S Value) :=
  match receiver with
  | .object i => after (Strings.toText ops.exec.strings h arg) (flags ops i)
  | _ => some (.typeError,h)

def Executed (ops : Ops S) (h : Heap S) (receiver arg : Value) (out : Outcome S Value) : Prop :=
  match receiver with
  | .object i => Follows (Strings.Coerced ops.exec.strings h arg .string
      ops.exec.strings.codec.asText) (Flagged ops i) out
  | _ => (Completion.typeError,h) = out

theorem run_iff : run ops h v arg = some out ↔ Executed ops h v arg out := by
  cases v with
  | symbol | primitive => exact ⟨Option.some.inj,congrArg some⟩
  | object => exact Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => flags_iff

theorem unique (left : Executed ops h v arg x) (right : Executed ops h v arg y) :
    x = y := Option.some.inj ((run_iff.mpr left).symm.trans (run_iff.mpr right))

end JsProof.Objects.RegExpMatches
