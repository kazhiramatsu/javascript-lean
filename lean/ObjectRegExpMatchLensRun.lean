import ObjectRegExpMatchLens

/-! Expose both return modes. An actual non-global match returns
the very object returned by exec, without a read of result[0]. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpMatchLens
open Values (Text)
open RegExpMatches (Ops request)
open RegExpQueryResult (Reader)
open RegExpQuery (strictWrite zero Written)
open Outcome (after Follows)
variable {S : Type} {ops : Ops S} {h : Heap S} {i : ObjectId} {s f : Text} {r : Reader S}

def choose (r : Reader S) (ops : Ops S) (i : ObjectId) (s f : Text) (h : Heap S) :=
  let q := request i s f
  if q.global then
    after (strictWrite ops.exec h i zero) fun _ =>
      collect r ops.exec q ops.arrayPrototype (ops.budget s)
  else RegExpUnit.expose (RegExpExec.run ops.exec h i s)

def Chosen (r : Reader S) (ops : Ops S) (i : ObjectId) (s f : Text) (h : Heap S) (out : Outcome S Value) :=
  let q := request i s f
  if q.global then
    Follows (Written ops.exec h i zero)
      (fun _ => Collected r ops.exec q ops.arrayPrototype (ops.budget s)) out
  else
    Follows (RegExpExec.Executes ops.exec h i s)
      (fun v t destination => (Completion.normal (RegExpUnit.external v),t) = destination) out

theorem choose_iff : choose r ops i s f h = some out ↔ Chosen r ops i s f h out := by
  unfold choose Chosen
  dsimp only
  split
  · exact Outcome.after_iff (fun _ => RegExpQuery.strict_iff) fun _ _ => collect_iff
  · exact Outcome.after_iff (fun _ => RegExpExec.run_iff)
      fun _ _ => ⟨Option.some.inj,congrArg some⟩

theorem single (no : (request i s f).global = false)
    (ok : RegExpExec.Executes ops.exec h i s (.normal (some j),t)) :
    choose r ops i s f h = some (.normal (.object j),t) := by
  apply choose_iff.mpr
  unfold Chosen
  dsimp only
  rw [no,ite_eq_right (by decide)]
  exact .normal ok rfl

theorem initial_failure (yes : (request i s f).global = true)
    (bad : Written ops.exec h i zero (.typeError,t)) :
    choose r ops i s f h = some (.typeError,t) := by
  apply choose_iff.mpr
  unfold Chosen
  dsimp only
  rw [ite_eq_left yes]
  exact .typeError bad

def flags (r : Reader S) (ops : Ops S) (i : ObjectId) (s : Text) (h : Heap S) :=
  after (RegExpFlags.access ops.exec.getter ops.flagsGetter ops.exec.fuel h i
      Strings.Protocol.flags) fun v t =>
    after (Strings.toText ops.exec.strings t v) (choose r ops i s)

def Flagged (r : Reader S) (ops : Ops S) (i : ObjectId) (s : Text) (h : Heap S) :=
  Follows (RegExpFlags.Accessed ops.exec.getter ops.flagsGetter ops.exec.fuel h i
      Strings.Protocol.flags) fun v t =>
    Follows (Strings.Coerced ops.exec.strings t v .string ops.exec.strings.codec.asText)
      (Chosen r ops i s)

theorem flags_iff : flags r ops i s h = some out ↔ Flagged r ops i s h out :=
  Outcome.after_iff (fun _ => RegExpFlags.access_iff) fun _ _ =>
    Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => choose_iff

def run (r : Reader S) (ops : Ops S) (h : Heap S) (receiver arg : Value) : Option (Outcome S Value) :=
  match receiver with
  | .object i => after (Strings.toText ops.exec.strings h arg) (flags r ops i)
  | _ => some (.typeError,h)

def Executed (r : Reader S) (ops : Ops S) (h : Heap S) (receiver arg : Value) (out : Outcome S Value) : Prop :=
  match receiver with
  | .object i => Follows (Strings.Coerced ops.exec.strings h arg .string
      ops.exec.strings.codec.asText) (Flagged r ops i) out
  | _ => (Completion.typeError,h) = out

theorem run_iff : run r ops h v arg = some out ↔ Executed r ops h v arg out := by
  cases v with
  | symbol | primitive => exact ⟨Option.some.inj,congrArg some⟩
  | object => exact Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => flags_iff

theorem agrees (ops : Ops S) (h : Heap S) (v arg : Value) :
    run (ordinary ops.exec) ops h v arg = RegExpMatches.run ops h v arg := rfl

theorem agrees_iff :
    Executed (ordinary ops.exec) ops h v arg out ↔ RegExpMatches.Executed ops h v arg out := by
  rw [← run_iff,agrees,RegExpMatches.run_iff]

end JsProof.Objects.RegExpMatchLens
