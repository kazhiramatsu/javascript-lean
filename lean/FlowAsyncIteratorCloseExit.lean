import FlowAsyncIteratorCloseReturn
import Test262AsyncIteratorCloseEffects

/-! Reading return precedes the call. A custom method increments the
close counter exactly once. A duplicate call is blocked. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorCloseComposition
open AsyncIteratorClose
open Flow.Linear (effect store fetch insist sequence store_bind store_then store_fetch
  store_read store_write store_test modify_eq require store_require)
open AsyncIteratorReject.Assertion (Constructor)
open FromSyncComposition (settle on allocate settledOn submitTo)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (root source)
open Assignment.Closing (returnKey)
open Keyed.Constructor (doneKey valueKey)
open AsyncIteratorCopy (Item)
open GeneratorMeta (V)

def leave (dst : Nat) (a : Active) (err : Constructor) : Action :=
  .read fun s => require (s.extra.state.closes = 0) <|
    fetch (Indexed.read a.heap a.iterator returnKey) fun method =>
      match a.attempt.source with
      | .literal .. => require (method = .undef) (submitReturn dst err .absent)
      | .custom ch => require (method = .object returning ∧ a.iterator = source)
          (.write (count s 1) (custom dst a err ch.exit))

theorem leave_eq (s : World) (dst : Nat) (a : Active) (err : Constructor) :
    store (leave dst a err) s = close s dst a err := by
  rw [leave,store_read,store_require,store_fetch,close]
  cases (guard (s.extra.state.closes = 0) : Option Unit) with
  | none => rfl
  | some =>
    cases Indexed.read a.heap a.iterator returnKey with
    | none => rfl
    | some fn =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      cases a.attempt.source with
      | literal =>
        dsimp only
        rw [store_require,submitReturn_eq]; rfl
      | custom =>
        dsimp only
        rw [store_require,store_write,custom_eq]; rfl

theorem no_duplicate {s : World} (called : s.extra.state.closes ≠ 0)
    (dst : Nat) (a : Active) (err : Constructor) :
    store (leave dst a err) s = none := by
  rw [leave,store_read,store_require,guard,ite_eq_right called]; rfl

def invoke (dst : Nat) (a : Active) (v : V) : Action :=
  match a.attempt.cause with
  | .locked =>
    fetch (ArrayFrom.ordinaryDefine a.heap a.target 0 v) fun
      | (.typeError,t) => leave dst {a with heap := t} .typeError
      | _ => .blocked "expected a refused data property"
  | .mapper b expected ctor =>
    let action := if b then ready (ctor.failure dst) dst (.mapFailed ctor) else leave dst a ctor
    match expected with
    | none => action
    | some n => require (v = ArrayFrom.index n) action

theorem invoke_eq (s : World) (dst : Nat) (a : Active) (v : V) :
    store (invoke dst a v) s = applyItem s dst a v := by
  rw [invoke,applyItem]
  cases a.attempt.cause with
  | locked =>
    dsimp only
    rw [store_fetch,lockedWrite]
    rcases ArrayFrom.ordinaryDefine a.heap a.target 0 v with _|⟨ans,t⟩
    · rfl
    cases ans with
    | typeError => exact leave_eq _ _ _ _
    | _ => rfl
  | mapper b expected ctor =>
    cases expected with
    | none => cases b with
      | true => exact ready_eq _ _ _ _
      | false => exact leave_eq _ _ _ _
    | some n =>
      dsimp only
      rw [store_require]
      cases (guard (v = ArrayFrom.index n) : Option Unit) with
      | none => rfl
      | some => cases b with
        | true => exact ready_eq _ _ _ _
        | false => exact leave_eq _ _ _ _

end JsProof.Test262.AsyncIteratorCloseComposition
