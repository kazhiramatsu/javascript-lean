import ObjectTypedOwnReflect
import FlowLinearQuery

/-! Traverse the live integer-indexed prefix one key at a time, then
append the receiver's own ordinary keys. No prototype is traversed.
An invalid or detached view can still have ordinary own keys. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedOwn
open Objects (Key Object ObjectId)
open Objects.TypedArrays (Witness)
open Objects.TypedArrays.Keys (plan emit)
open Linear.Query (eval trace)
variable {w : Witness} {o : Object} {ks : List Key}
open Objects.TypedArrays.Keys (Ordinary strings symbols enumerate invalid detached)
open Objects.Assign (indexKey)

def indices (i : Nat) : Nat → List Key → Linear.Query.Op (List Key)
  | 0,tail => .done tail
  | n+1,tail => .read fun _ =>
      (indices (i+1) n tail).bind fun rest => .done (indexKey i :: rest)

theorem indices_eq (i n : Nat) (tail : List Key) :
    eval (indices i n tail) = some (emit i n tail) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change eval ((indices (i+1) n tail).bind fun rest => .done (indexKey i :: rest)) = _
    rw [Linear.Query.bind,ih]
    rfl

def keys (w : Witness) (o : Object) : Linear.Query.Op (List Key) :=
  .read fun _ => indices 0 (w.length.getD 0) o.ownKeys

def Listed (w : Witness) (o : Object) (ks : List Key) :=
  VM.Trace Linear.expansion (VM.start (keys w o) ()) (VM.start (.done ks) ())

theorem keys_eq (w : Witness) (o : Object) :
    eval (keys w o) = some (plan w o).expand :=
  indices_eq _ _ _

theorem listed_iff : Listed w o ks ↔ (plan w o).expand = ks := by
  rw [Listed,trace,keys_eq,Option.some.injEq]

theorem ordered (names : Ordinary o) (run : Listed w o ks) :
    ks = emit 0 (w.length.getD 0) (strings o.creationOrder ++ symbols o.creationOrder) :=
  (listed_iff.mp run).symm.trans (enumerate names w)

theorem out_of_bounds (bad : w.outOfBounds = true) :
    Listed w o ks ↔ o.ownKeys = ks := by
  rw [listed_iff,invalid bad]

theorem after_detach :
    Listed {w with capacity := .detached} o ks ↔ o.ownKeys = ks := by
  rw [listed_iff,detached]

end JsProof.Flow.TypedOwn
