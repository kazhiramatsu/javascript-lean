import FlowClassRegExpAdvance
import FlowClassRegExpExtract
import ObjectRegExpSplit

/-! Each capture access runs on the heap left by the previous definition.
    A captured object is copied by identity without conversion. An ordinary
    data property definition extends the array length without a setter. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.SplitSchedule
open Objects
open Values (Text Number)
open ObjectEffect (Code next)
open Effect (Implements)
open PatternProtocol (Models Methods)
open ReplacementSchedule (proceed get get_iff write write_iff number number_iff)
open RegExpSplit (Request Cursor)
open OrdinaryAccess (Dispatcher Dispatches)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : RegExpExec.Ops S}
variable {set : Dispatcher S Q R}

def append (array index : Nat) (v : Objects.Value) :
    Plan (Heap S) Q R Unit := .read fun h =>
  match RegExpSplit.append h array index v with
  | none => .blocked "split array definition"
  | some t => .write t (.done ())

theorem append_iff {array i v h t} :
    Runs sys (append array i v) h () t ↔ RegExpSplit.Appended h array i v t := by
  rw [append,Runs.read_iff,← RegExpSplit.append_iff]
  cases RegExpSplit.append h array i v with
  | none => constructor <;> intro no <;> cases no
  | some u =>
    rw [Runs.write_iff,Runs.done_iff,Option.some.injEq]
    exact ⟨fun ok => ok.2,fun eq => ⟨rfl,eq⟩⟩

theorem after_append (a n v) {A : Type} {p : Code S Q R A} {f : ObjectEffect.Operation S A}
    (ok : Implements sys p f) :
    Implements sys ((append a n v).bind fun _ => p) fun h => (RegExpSplit.append h a n v).bind f := by
  intro h out t
  dsimp only
  rw [Runs.bind_iff,Assign.bind_some_iff]
  exact ⟨fun ⟨_,u,hit,tail⟩ => ⟨u,RegExpSplit.append_iff.mpr (append_iff.mp hit),ok.mp tail⟩,
    fun ⟨u,hit,tail⟩ => ⟨(),u,append_iff.mpr (RegExpSplit.append_iff.mp hit),ok.mpr tail⟩⟩

def copy (m : Methods S Q R) (ops : RegExpExec.Ops S) (q : Request) (i e : Nat) :
    Nat → Nat → Nat → Code S Q R (Option Cursor)
  | 0,_,n => .done (.normal (RegExpSplit.resume q e n))
  | k+1,j,n => next (get m ops i (Assign.indexKey j)) fun v =>
    (append q.array n v).bind fun _ => copy m ops q i e k (j+1) (n+1)

theorem copy_iff (ok : Models sys m ops) (q i e k j n) :
    Implements sys (copy m ops q i e k j n) (RegExpSplit.copy ops q i e k j n) := by
  induction k generalizing j n with
  | zero => exact Implements.done _
  | succ k ih =>
    intro h out t
    rw [copy,RegExpSplit.copy]
    exact proceed (get_iff ok i _) fun v => after_append _ _ v (ih _ _)

theorem copied (ok : Models sys m ops) {q i e k j n h out t} :
    Runs sys (copy m ops q i e k j n) h out t ↔
      RegExpSplit.Copied ops q i e k j n h (out,t) :=
  (copy_iff ok q i e k j n).trans RegExpSplit.copy_iff

end JsProof.Flow.SplitSchedule
