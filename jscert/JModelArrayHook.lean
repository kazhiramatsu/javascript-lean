import JModelArrayChanges
import Test262ArrayHook

/-!
The hook runs on the source as receiver. Its body updates the counter.
The final false [[Set]] and the resulting TypeError use exactly the heap
from the hook (and any required deletion), before assertion evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ArrayHooked
open Test262 Test262.ArrayHook
open GeneratorMeta (key)
open ArrayBorrow (slot name)
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Objects.Assign (lengthKey)
variable {h t : Memory} {p : ArrayHook.Program}

def Blocked (p : ArrayHook.Program) (h t : Memory) :=
  Objects.Get IteratorCells.invoke h source (key (name p.method)) (.object source)
    h.nodes.length (.normal (.object (slot p.method)),h) ∧
  Triggered p h t ∧
  Objects.Set p.calls t source lengthKey (Objects.ArrayCallback.indexValue p.hook.finalSize)
    (.object source) t.nodes.length (.normal false,t) ∧
  ArrayActions.Rejected p.ops h ⟨.ends p.method,.object source,p.values⟩ 2 t

theorem blocked_iff : Blocked p h t ↔ Failed p h t :=
  and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ArrayActions.rejected_iff

theorem attempted (hit : Blocked p h t) :
    ∃ plan u, UpdateTrace.Prepared p.ops h ⟨.ends p.method,.object source,p.values⟩ (.normal plan) u ∧
      plan.script.length = 2 ∧ ArrayActions.Fault p.ops u plan.script t ∧
      ∀ cap out, UpdateTrace.Run p.ops h ⟨.ends p.method,.object source,p.values⟩ cap out ↔
        out = (.typeError,t) ∧ 2 ≤ cap := by
  have bad := hit.2.2.2
  have all := ArrayActions.reservation bad
  rcases bad with ⟨_,never⟩ | ⟨plan,u,start,size,fail⟩
  · cases never
  · exact ⟨plan,u,start,size,fail,all⟩

def Seen (p : ArrayHook.Program) :=
  ∃ h t u, Installed p h ∧ Blocked p h t ∧ Observed p t u

theorem seen_iff : Seen p ↔ Passed p :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr blocked_iff Iff.rfl

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Bool} {src : String} :
    Pass mode src ↔ Accepted sys s lexAll parse mode src Seen :=
  Series.file fun _ => seen_iff.symm

end JsProof.JSCert.Registered.ArrayHooked
