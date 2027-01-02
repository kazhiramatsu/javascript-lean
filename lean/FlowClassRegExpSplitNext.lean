import FlowClassRegExpSplitProbe

/-! When the cursor reaches the subject boundary the remaining suffix
    is appended exactly once. A match that reaches the output limit
    exits earlier and does not take this branch. -/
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

def finish (array n : Nat) (v : Objects.Value) {A : Type} (a : A) : Code S Q R A :=
  (append array n v).bind fun _ => .done (.normal a)

theorem finish_iff (array n v) {A : Type} (a : A) :
    Implements sys (finish array n v a) (fun h =>
      (RegExpSplit.append h array n v).map fun t => (.normal a,t)) := by
  intro h answer t
  dsimp only
  rw [finish,Runs.bind_iff]
  cases hit : RegExpSplit.append h array n v with
  | none =>
    constructor
    · rintro ⟨_,_,add,_⟩
      rw [append_iff,← RegExpSplit.append_iff,hit] at add
      cases add
    intro no; cases no
  | some u =>
    constructor
    · rintro ⟨_,_,add,done⟩
      cases done
      rw [append_iff,← RegExpSplit.append_iff,hit] at add
      rw [Option.some.inj add]
      rfl
    intro passed
    cases passed
    exact ⟨(),_,append_iff.mpr (RegExpSplit.append_iff.mp hit),.done⟩

def advance (m : Methods S Q R) (set : Dispatcher S Q R) (ops : RegExpExec.Ops S)
    (q : Request) (x : Cursor) : Code S Q R (Option Cursor) :=
  if x.index < q.subject.length then probe m set ops q x
  else finish q.array x.count (RegExpSplit.suffix q x) none

theorem advance_iff (ok : Models sys m ops) (store : Dispatches sys set ops.setter)
    {q x h a t} :
    Runs sys (advance m set ops q x) h a t ↔ RegExpSplit.Next ops q x h (a,t) := by
  rw [advance,← RegExpSplit.next_iff,RegExpSplit.next]
  by_cases inside : x.index < q.subject.length
  · rw [ite_eq_left inside,ite_eq_left inside]
    exact probe_iff ok store ..
  rw [ite_eq_right inside,ite_eq_right inside]
  exact finish_iff ..

end JsProof.Flow.SplitSchedule
