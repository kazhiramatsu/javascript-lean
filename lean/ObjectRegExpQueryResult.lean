import ObjectRegExpQuery
import ObjectProxyDispatch

/-! ECMA-262 (2025) §22.2.6.12. Abstract only the final Get(result,
"index"). The ordinary instance runs the previous semantics. A second
instance performs the full proxy internal method at that boundary. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpQueryResult
open Values (Text)
open RegExpExec (Ops lastKey)
open RegExpUnit (indexKey)
open RegExpQuery (adjust Adjusted zero miss adjust_iff)
open Outcome (after Follows)

structure Reader (S : Type) where
  get : Heap S → ObjectId → Option (Outcome S Value)
  Read : Heap S → ObjectId → Outcome S Value → Prop
  exactRead : ∀ {h j out}, get h j = some out ↔ Read h j out

variable {S : Type} {ops : Ops S} {h t u : Heap S} {i j : ObjectId} {s : Text}
  {v prev arg : Value} {a : Option ObjectId} {out : Outcome S Value} {r : Reader S}

def ordinary (ops : Ops S) : Reader S where
  get h j := RegExpExec.get ops h j indexKey
  Read h j := RegExpExec.Read ops h j indexKey
  exactRead := RegExpExec.read_iff

def proxies (hooks : Proxies.Hooks S) (getter : Calls S) : Reader S where
  get h j := Proxies.get hooks getter h j indexKey (.object j)
  Read h j out := Proxies.get hooks getter h j indexKey (.object j) = some out
  exactRead := Iff.rfl

def result (r : Reader S) (h : Heap S) : Option ObjectId → Option (Outcome S Value)
  | none => some (.normal miss,h)
  | some j => r.get h j

def Returned (r : Reader S) (h : Heap S) (a : Option ObjectId) (out : Outcome S Value) : Prop :=
  match a with
  | none => (.normal miss,h) = out
  | some j => r.Read h j out

theorem result_iff : result r h a = some out ↔ Returned r h a out := by
  cases a with
  | none => exact ⟨Option.some.inj,congrArg some⟩
  | some => exact r.exactRead

def restore (ops : Ops S) (r : Reader S) (i : ObjectId) (prev : Value) (a : Option ObjectId)
    (h : Heap S) :=
  after (RegExpExec.get ops h i lastKey) fun current t =>
    after (adjust ops t i current prev) fun _ u => result r u a

def Restored (ops : Ops S) (r : Reader S) (i : ObjectId) (prev : Value) (a : Option ObjectId)
    (h : Heap S) :=
  Follows (RegExpExec.Read ops h i lastKey) fun current t =>
    Follows (Adjusted ops t i current prev) fun _ u => Returned r u a

theorem restore_iff :
    restore ops r i prev a h = some out ↔ Restored ops r i prev a h out :=
  Outcome.after_iff (fun _ => RegExpExec.read_iff) fun _ _ =>
    Outcome.after_iff (fun _ => adjust_iff) fun _ _ => result_iff

def search (ops : Ops S) (r : Reader S) (i : ObjectId) (s : Text) (h : Heap S) :=
  after (RegExpExec.get ops h i lastKey) fun previous t =>
    after (adjust ops t i previous zero) fun _ u =>
      after (RegExpExec.run ops u i s) (restore ops r i previous)

def Searched (ops : Ops S) (r : Reader S) (i : ObjectId) (s : Text) (h : Heap S) :=
  Follows (RegExpExec.Read ops h i lastKey) fun previous t =>
    Follows (Adjusted ops t i previous zero) fun _ u =>
      Follows (RegExpExec.Executes ops u i s) (Restored ops r i previous)

theorem search_iff : search ops r i s h = some out ↔ Searched ops r i s h out :=
  Outcome.after_iff (fun _ => RegExpExec.read_iff) fun _ _ =>
    Outcome.after_iff (fun _ => adjust_iff) fun _ _ =>
      Outcome.after_iff (fun _ => RegExpExec.run_iff) fun _ _ => restore_iff

def run (ops : Ops S) (r : Reader S) (h : Heap S) (receiver arg : Value) :
    Option (Outcome S Value) :=
  match receiver with
  | .object i => after (Strings.toText ops.strings h arg) (search ops r i)
  | _ => some (.typeError,h)

def Executed (ops : Ops S) (r : Reader S) (h : Heap S) (receiver arg : Value)
    (out : Outcome S Value) : Prop :=
  match receiver with
  | .object i => Follows (Strings.Coerced ops.strings h arg .string ops.strings.codec.asText)
      (Searched ops r i) out
  | _ => (Completion.typeError,h) = out

theorem run_iff : run ops r h v arg = some out ↔ Executed ops r h v arg out := by
  cases v with
  | symbol | primitive => exact ⟨Option.some.inj,congrArg some⟩
  | object => exact Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => search_iff

theorem ordinary_eq (ops : Ops S) (h : Heap S) (v arg : Value) :
    run ops (ordinary ops) h v arg = RegExpQuery.run ops h v arg := rfl

theorem ordinary_iff : Executed ops (ordinary ops) h v arg out ↔ RegExpQuery.Executed ops h v arg out := by
  rw [← run_iff,ordinary_eq,RegExpQuery.run_iff]

theorem after_restore (second : RegExpExec.Read ops h i lastKey (.normal v,t))
    (saved : Adjusted ops t i v prev (.normal (),u)) (index : r.Read u j out) :
    restore ops r i prev (some j) h = some out :=
  restore_iff.mpr (.normal second (.normal saved index))

theorem failed_restore (second : RegExpExec.Read ops h i lastKey (.normal v,t))
    (bad : Adjusted ops t i v prev (.throwValue reason,u)) :
    restore ops r i prev a h = some (.throwValue reason,u) :=
  restore_iff.mpr (.normal second (.thrown bad))

end JsProof.Objects.RegExpQueryResult
