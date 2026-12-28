import Test262DateCapture

/-!
The object follows zero or more numeric arguments. The argument object
and the saved this value come from the same invocation that returns the
number used in the date edit. Both remain observable after the write.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateValue
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateTable (Table Invoked)
open DateRealm (Holds)
open DateStatic (Ready)
open DateHook (Hook)

variable {r : Table} {w : World Nat} {i f j utc : ObjectId}
  {e : Epoch} {m : Method} {xs : List Epoch} {n : Int}

def convertArg (r : Table) (j : ObjectId) (n : Int) : Coerce Nat
  | .object k,w => if k = j then numeric (Epoch.finite n).value (receive r w) else none
  | v,w => numeric v w

theorem convertedArg (r : Table) (w : World Nat) (j : ObjectId)
    (valid : xs.all Epoch.safe = true) (safe : (Epoch.finite n).safe = true) :
    Converts (convertArg r j n) (xs.map Epoch.value ++ [.object j]) w
      (.normal (xs ++ [.finite n])) (receive r w) := by
  induction xs with
  | nil =>
    refine .more (n := .finite n) ?_ .done
    rw [convertArg,ite_eq_left rfl]
    exact numeric_exact safe _
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at valid
    refine .more (n := x) ?_ (ih valid.2)
    have completed := numeric_exact valid.1 w
    cases x <;> exact completed

def firstEdit (m : Method) (e : Epoch) (xs : List Epoch) (n : Int) : Option Edit := do
  guard (decide (xs.length+1 ≤ m.arity))
  numericEdit m e (xs ++ [.finite n])

structure Initial (r : Table) (w : World Nat) (i j f : ObjectId) (m : Method)
    (xs : List Epoch) (n : Int) (out : Epoch) (t : World Nat) : Prop where
  path : Invoked r m w i
  capture : Captured r w j f n (receive r w)
  execution : Update m (convertArg r j n) w i
    (xs.map Epoch.value ++ [.object j]) (.normal out) t
  args : t.heap.node w.heap.nodes.length = some (record r)
  length : IntrinsicOwn.Reads t.heap w.heap.nodes.length Assign.lengthKey (ArrayCallback.indexValue 0)
  count : t.heap.extra = w.heap.extra + 1

theorem initial (pre : Ready r utc w) (obj : Holds r.realm w i e)
    (hook : Hook r w j f) {a} (ok : firstEdit m e xs n = some a) :
    ∃ t, Initial r w i j f m xs n a.result t ∧
      Ready r utc t ∧ Holds r.realm t i (a.slot e) := by
  rw [firstEdit] at ok
  obtain ⟨_,le,op⟩ := GeneratorMeta.unpack ok
  have c := calculated op
  have all := c.small
  rw [List.all_append,Bool.and_eq_true,List.all_cons,Bool.and_eq_true] at all
  have form : supplied m (xs.map Epoch.value ++ [.object j]) = xs.map Epoch.value ++ [.object j] := by
    have nz : (xs.map Epoch.value ++ [Value.object j]).isEmpty = false := by cases xs <;> rfl
    rw [supplied,nz,ite_eq_right (by decide : ¬ false = true)]
    apply List.take_of_length_le
    rw [List.length_append,List.length_map]
    exact of_decide_eq_true (GeneratorMeta.guarded le)
  obtain ⟨live,held⟩ := preserved pre obj
  have ran := captured hook n
  have keep := (a.frame (receive r w) i).1
  refine ⟨a.after (receive r w) i,⟨DateTable.invoked pre.table c.listed obj.node,ran,
    .normal obj.slot c.positive ?_ c.operation,?_,?_,?_⟩,
    live.frame keep (live.table.after (DateTable.Holds.distinct live.table held) a),
    DateTable.held held c.valid⟩
  · rw [form]
    exact convertedArg _ _ _ all.1 all.2.1
  · rw [keep]; exact ran.args
  · rw [keep]; exact ran.length
  · rw [keep]; exact ran.count

end JsProof.Test262.DateValue
