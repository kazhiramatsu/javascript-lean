import Test262DateValueRead

/-!
Every subsequent invocation consumes the previous slot. Allocations
by the expected-value computation preserve all existing bindings, and
primitive conversions never run the original object's callback.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateValue
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateStatic (Ready)
open DateTable (Table)
open DateRealm (Holds)
open DateSetter (Computed)
open GeneratorMeta (unpack guarded)

def step (old : Epoch) (q : Row) : Option Epoch := do
  let a ← primitive q.method old q.args
  let v := a.slot old
  guard (q.expected.check a.result v)
  return v

def run : Epoch → List Row → Option Epoch
  | e,[] => some e
  | e,q::qs => do run (← step e q) qs

def Action (r : Table) (utc i : ObjectId) (w : World Nat) (q : Row)
    (t : World Nat) (v : Epoch) :=
  ∃ a out, Applied r w i q.method q.args out a ∧
    Computed r utc a q.expected out v t ∧ Holds r.realm t i v

inductive Sequence (r : Table) (utc i : ObjectId) :
    World Nat → List Row → World Nat → Epoch → Prop where
  | done : Holds r.realm w i e → Sequence r utc i w [] w e
  | next : Action r utc i w q a v → Sequence r utc i a qs t e →
      Sequence r utc i w (q::qs) t e

variable {r : Table} {utc i : ObjectId} {w : World Nat} {e v : Epoch}

theorem action (pre : Ready r utc w) (obj : Holds r.realm w i e)
    {q : Row} (ok : step e q = some v) :
    ∃ t, Action r utc i w q t v ∧ Ready r utc t ∧
      Holds r.realm t i v ∧ t.heap.extra = w.heap.extra := by
  rw [step] at ok
  obtain ⟨a,write,ok⟩ := unpack ok
  obtain ⟨_,expect,ok⟩ := unpack ok
  cases ok
  obtain ⟨op,table,held⟩ := applied pre.table obj write
  have after := pre.frame op.frame table
  obtain ⟨t,goal,ext⟩ := DateSetter.computed after (guarded expect)
  have endState := DateSetter.keep held ext
  exact ⟨t,⟨_,_,op,goal,endState⟩,after.preserved ext,endState,
    ext.1.trans (congrArg Heap.extra op.frame)⟩

theorem sequence (pre : Ready r utc w) (obj : Holds r.realm w i e)
    {qs : List Row} (ok : run e qs = some v) :
    ∃ t, Sequence r utc i w qs t v ∧ Holds r.realm t i v ∧ t.heap.extra = w.heap.extra := by
  induction qs generalizing w e with
  | nil => cases ok; exact ⟨_,.done obj,obj,rfl⟩
  | cons q qs ih =>
    rw [run] at ok
    obtain ⟨x,first,rest⟩ := unpack ok
    obtain ⟨u,call,post,held,seen⟩ := action pre obj first
    obtain ⟨t,path,last,count⟩ := ih post held rest
    exact ⟨t,.next call path,last,count.trans seen⟩

end JsProof.Test262.DateValue
