import JModelArrayBareBind
import JModelCallbackEvent

/-!
Couple the descriptor installer to the forEach machine. At an arbitrary
position the callback gets the global object, the encoded key, index
and live array. Its exact pre- and post-states are the boundary objects
of the two installer fragments.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.BareArray
open Objects ArrayBare
open Objects.ArrayBare.Guards (world encode loop ops request events app)
open Objects.ArrayCallback (Event)
variable {i : Nat} {o z : Object} {keys left right : List Key} {k : Key}

theorem event_count (i : Nat) (keys : List Key) : (events i keys).length = keys.length := by
  induction keys generalizing i with
  | nil => rfl
  | cons k ks ih => rw [events,List.length_cons,List.length_cons,ih]

theorem whole (ok : Replay install keys (o,i) (z,i+keys.length))
    (fit : keys.length ≤ Arrays.maxLength) (mode : Bool) (call : Calls Guards.State) :
    CallbackSegment.Whole (ops call) (world (keys.map encode) o i) (request mode)
      ⟨.normal .undef,world (keys.map encode) z (i+keys.length),events 0 keys⟩ :=
  CallbackSegment.whole_iff.mpr (Guards.executes call mode fit (installed_iff.mp ok).1)

theorem required (ok : Replay install keys (o,i) (z,i+keys.length))
    (fit : keys.length ≤ Arrays.maxLength) (mode : Bool) (call : Calls Guards.State) {n : Nat} :
    (∃ tr, CallbackSegment.Bounded (ops call) (world (keys.map encode) o i)
      (request mode) n tr) ↔ keys.length ≤ n := by
  rw [(whole ok fit mode call).required]
  exact (event_count 0 keys).symm ▸ Iff.rfl

theorem point :
    left.length < ((left ++ k :: right).map encode).length ∧
    Arrays.slot (((left ++ k :: right).map encode).map some) left.length = some (encode k) := by
  induction left with
  | nil => exact ⟨Nat.zero_lt_succ _,rfl⟩
  | cons x xs ih => exact ⟨Nat.succ_lt_succ ih.1,ih.2⟩

theorem install_at (ok : Replay install (left ++ k :: right) (o,i)
    (z,i+(left ++ k :: right).length)) (fit : (left ++ k :: right).length ≤ Arrays.maxLength)
    (mode : Bool) (call : Calls Guards.State) :
    let xs := (left ++ k :: right).map encode
    let j := i + left.length
    let a := app left.length (encode k)
    ∃ before after, Replay install left (o,i) (before,j) ∧
      Properties.Applied before k (getter j) after ∧
      (ops call).invoke (world xs before j) a = some (.normal .undef,world xs after (j+1)) ∧
      (loop call mode xs.length).tick (world xs before j) {} left.length =
        some ⟨⟨left.length,.normal (some (encode k)),some a⟩,.normal (.more {}),
          world xs after (j+1)⟩ ∧
      Replay install right (after,j+1) (z,i+(left ++ k :: right).length) := by
  obtain ⟨⟨before,n⟩,pre,tail⟩ := append.mp ok
  cases (installed_iff.mp pre).2
  obtain ⟨⟨after,m⟩,head,last⟩ := cons.mp tail
  obtain ⟨applied,rfl⟩ := install_iff.mp head
  have size : ((left ++ k :: right).map encode).length ≤ Arrays.maxLength := by
    rw [List.length_map]; exact fit
  have pos := point (left:=left) (right:=right) (k:=k)
  exact ⟨before,after,pre,applied,Guards.applied call applied,
    Guards.tick call mode size pos.1 pos.2 applied,last⟩

end JsProof.JSCert.Registered.BareArray
