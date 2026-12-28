import ObjectRegExpDisplay
import ObjectRegExpUnitExec

/-! ECMA-262 (2025) §22.2.6.17. The generic toString method
checks the receiver before it reads source. Only the normal source
conversion reaches flags. Both reads preserve the original receiver.
An unsupported final length is outside the executable fragment. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpToString
open Values (Text)
open RegExpUnit (Ops)
open RegExpConstructor (sourceKey)
open Strings.Protocol (flags)
open Outcome (after Follows)

variable {S : Type}

def combine (s f : Text) : Text := 47 :: s ++ 47 :: f

def read (ops : Ops S) (i : ObjectId) (k : Key) (h : Heap S) :=
  after (get ops.getter h i k (.object i) ops.fuel) fun v t => Strings.toText ops.strings t v

def Read (ops : Ops S) (i : ObjectId) (k : Key) (h : Heap S) :=
  Follows (Get ops.getter h i k (.object i) ops.fuel) fun v t =>
    Strings.Coerced ops.strings t v .string ops.strings.codec.asText

def finish (s f : Text) (h : Heap S) : Option (Outcome S Text) :=
  if Strings.allowed (combine s f) then some (.normal (combine s f),h) else none

def Finished (s f : Text) (h : Heap S) (out : Outcome S Text) :=
  Strings.allowed (combine s f) = true ∧ (Completion.normal (combine s f),h) = out

def run (ops : Ops S) (h : Heap S) : Value → Option (Outcome S Text)
  | .object i => after (read ops i sourceKey h) fun s t =>
      after (read ops i flags t) (finish s)
  | _ => some (.typeError,h)

def Executed (ops : Ops S) (h : Heap S) (v : Value) (out : Outcome S Text) :=
  match v with
  | .object i => Follows (Read ops i sourceKey h) (fun s t =>
      Follows (Read ops i flags t) (Finished s)) out
  | _ => (Completion.typeError,h) = out

variable {ops : Ops S} {h t u : Heap S}

theorem read_iff : read ops i k h = some out ↔ Read ops i k h out :=
  Outcome.after_iff (fun _ => get_iff.symm) fun _ _ => Strings.coerce_iff

theorem finish_iff : finish s f h = some out ↔ Finished s f h out := by
  unfold finish Finished
  split
  next ok => exact ⟨fun eq => ⟨ok,Option.some.inj eq⟩,fun yes => congrArg some yes.2⟩
  next no => exact ⟨fun eq => (by cases eq),fun yes => False.elim (no yes.1)⟩

theorem run_iff : run ops h v = some out ↔ Executed ops h v out := by
  cases v with
  | primitive | symbol => exact ⟨Option.some.inj,congrArg some⟩
  | object i =>
    exact Outcome.after_iff (fun _ => read_iff) fun _ _ => Outcome.after_iff (fun _ => read_iff) fun _ _ => finish_iff

theorem deterministic (a : Executed ops h v x) (b : Executed ops h v y) :
    x = y := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem primitive (ops : Ops S) (h : Heap S) (d : Values.Datum) :
    Executed ops h (.primitive d) (.typeError,h) := rfl

theorem symbol (ops : Ops S) (h : Heap S) (id : SymbolId) :
    Executed ops h (.symbol id) (.typeError,h) := rfl

theorem source_throw (hit : Get ops.getter h i sourceKey (.object i) ops.fuel (.throwValue e,t)) :
    Executed ops h (.object i) (.throwValue e,t) :=
  Follows.thrown (Follows.thrown hit)

theorem conversion_throw
    (hit : Get ops.getter h i sourceKey (.object i) ops.fuel (.normal v,t))
    (err : Strings.toText ops.strings t v = some (.throwValue e,u)) :
    Executed ops h (.object i) (.throwValue e,u) :=
  Follows.thrown (Follows.normal hit (Strings.coerce_iff.mp err))

theorem flags_throw (ok : Read ops i sourceKey h (.normal s,t))
    (hit : Get ops.getter t i flags (.object i) ops.fuel (.throwValue e,u)) :
    Executed ops h (.object i) (.throwValue e,u) :=
  Follows.normal ok (Follows.thrown (Follows.thrown hit))

end JsProof.Objects.RegExpToString
