import ObjectRegExpCursorWrite
import ObjectRegExpUnitArray

/-! ECMA-262 (2025) §22.2.6.12, RegExp.prototype[@@search].
Initialization and restoration each have a SameValue guard. Restoration
uses the second read, including on a miss, and precedes result.index.
Abrupt exec bypasses the entire restoration path. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpQuery
open Values (Text)
open RegExpExec (Ops lastKey)
open RegExpUnit (indexKey)
open Outcome (after Follows)
variable {S : Type} {ops : Ops S} {h t u : Heap S} {i j : ObjectId} {s : Text}
  {v prev arg : Value} {a : Option ObjectId} {out : Outcome S Value}

def miss := Value.primitive (.number (.ofInt (-1)))

def result (ops : Ops S) (h : Heap S) : Option ObjectId → Option (Outcome S Value)
  | none => some (.normal miss,h)
  | some j => RegExpExec.get ops h j indexKey

def Returned (ops : Ops S) (h : Heap S) (a : Option ObjectId) (out : Outcome S Value) : Prop :=
  match a with
  | none => (.normal miss,h) = out
  | some j => RegExpExec.Read ops h j indexKey out

theorem result_iff : result ops h a = some out ↔ Returned ops h a out := by
  cases a with
  | none => exact ⟨Option.some.inj,congrArg some⟩
  | some => exact RegExpExec.read_iff

def restore (ops : Ops S) (i : ObjectId) (prev : Value) (a : Option ObjectId) (h : Heap S) :=
  after (RegExpExec.get ops h i lastKey) fun current t =>
    after (adjust ops t i current prev) fun _ u => result ops u a

def Restored (ops : Ops S) (i : ObjectId) (prev : Value) (a : Option ObjectId) (h : Heap S) :=
  Follows (RegExpExec.Read ops h i lastKey) fun current t =>
    Follows (Adjusted ops t i current prev) fun _ u => Returned ops u a

theorem restore_iff :
    restore ops i prev a h = some out ↔ Restored ops i prev a h out :=
  Outcome.after_iff (fun _ => RegExpExec.read_iff) fun _ _ =>
    Outcome.after_iff (fun _ => adjust_iff) fun _ _ => result_iff

def search (ops : Ops S) (i : ObjectId) (s : Text) (h : Heap S) :=
  after (RegExpExec.get ops h i lastKey) fun previous t =>
    after (adjust ops t i previous zero) fun _ u =>
      after (RegExpExec.run ops u i s) (restore ops i previous)

def Searched (ops : Ops S) (i : ObjectId) (s : Text) (h : Heap S) :=
  Follows (RegExpExec.Read ops h i lastKey) fun previous t =>
    Follows (Adjusted ops t i previous zero) fun _ u =>
      Follows (RegExpExec.Executes ops u i s) (Restored ops i previous)

theorem search_iff : search ops i s h = some out ↔ Searched ops i s h out :=
  Outcome.after_iff (fun _ => RegExpExec.read_iff) fun _ _ =>
    Outcome.after_iff (fun _ => adjust_iff) fun _ _ =>
      Outcome.after_iff (fun _ => RegExpExec.run_iff) fun _ _ => restore_iff

def run (ops : Ops S) (h : Heap S) (receiver arg : Value) : Option (Outcome S Value) :=
  match receiver with
  | .object i => after (Strings.toText ops.strings h arg) (search ops i)
  | _ => some (.typeError,h)

def Executed (ops : Ops S) (h : Heap S) (receiver arg : Value) (out : Outcome S Value) : Prop :=
  match receiver with
  | .object i => Follows (Strings.Coerced ops.strings h arg .string ops.strings.codec.asText)
      (Searched ops i) out
  | _ => (Completion.typeError,h) = out

theorem run_iff : run ops h v arg = some out ↔ Executed ops h v arg out := by
  cases v with
  | symbol | primitive => exact ⟨Option.some.inj,congrArg some⟩
  | object => exact Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => search_iff

theorem unique (left : Executed ops h v arg x) (right : Executed ops h v arg y) :
    x = y := Option.some.inj ((run_iff.mpr left).symm.trans (run_iff.mpr right))

theorem no_restore (first : RegExpExec.Read ops h i lastKey (.normal prev,t))
    (start : Adjusted ops t i prev zero (.normal (),u))
    (bad : RegExpExec.Executes ops u i s (.throwValue reason,z)) :
    search ops i s h = some (.throwValue reason,z) :=
  search_iff.mpr (.normal first (.normal start (.thrown bad)))

theorem restored_miss (second : RegExpExec.Read ops h i lastKey (.normal v,t))
    (saved : Adjusted ops t i v prev (.normal (),u)) :
    restore ops i prev none h = some (.normal miss,u) :=
  restore_iff.mpr (.normal second (.normal saved rfl))

theorem restored_hit (second : RegExpExec.Read ops h i lastKey (.normal v,t))
    (saved : Adjusted ops t i v prev (.normal (),u))
    (index : RegExpExec.Read ops u j indexKey out) :
    restore ops i prev (some j) h = some out :=
  restore_iff.mpr (.normal second (.normal saved index))

end JsProof.Objects.RegExpQuery
