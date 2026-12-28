import Test262DateHook

/-!
Calling valueOf increments the counter and invokes setTime on the
same date. The outer operation uses its saved value even when the nested
write made the current slot invalid or restored a previously invalid date.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateHook
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateTable (Table Ready Wrote Invoked)
open DateRealm (Holds)
variable {r : Table} {w t : World Nat} {i j f : ObjectId}
  {e input : Epoch} {inner outer : Edit} {answer : Int} {m : Method}

def run (i j : ObjectId) (input : Epoch) (answer : Int) : Coerce Nat := fun v w =>
  if v = .object j then
    match enter (bump w) (.object i) [input.value] (setter .setTime numeric) with
    | some (.normal _,u) => numeric (Epoch.finite answer).value u
    | some (.throwValue x,u) => some (.throwValue x,u)
    | some (.typeError,u) => some (.typeError,u)
    | none => none
  else none

structure Converted (r : Table) (w : World Nat) (i j f : ObjectId) (input : Epoch)
    (answer : Int) (inner : Edit) (t : World Nat) : Prop where
  object : Hook r w j f
  nested : Wrote r .setTime (bump w) i [input] inner.result t
  lookup : Primitive w j f answer t
  counter : t.heap.extra = w.heap.extra + 1
  execution : run i j input answer (.object j) w = some (.normal (.finite answer),t)

theorem converted (pre : Ready r w) (obj : Holds r.realm w i e)
    (hook : Hook r w j f) (safe : (Epoch.finite answer).safe = true)
    (action : numericEdit .setTime e [input] = some inner) :
    ∃ t, Converted r w i j f input answer inner t ∧ Ready r t ∧
      Holds r.realm t i (inner.slot e) := by
  have live : Ready r (bump w) := pre.objects rfl pre.base.bare
  have held : Holds r.realm (bump w) i e := ⟨obj.node,obj.slot,obj.valid⟩
  obtain ⟨write,after,more⟩ := DateTable.wrote live held action
  refine ⟨_,⟨hook,write,primitive hook _ write.frame,?_,?_⟩,after,more⟩
  · rw [write.frame]; rfl
  · rw [run,ite_eq_left rfl]
    have call := write.body.run
    change enter (bump w) (.object i) [input.value] (setter .setTime numeric) = _ at call
    rw [call]
    exact numeric_exact safe _

structure Applied (r : Table) (w : World Nat) (i j f : ObjectId)
    (m : Method) (input : Epoch) (answer : Int) (inner outer : Edit) (t : World Nat) : Prop where
  path : Invoked r m w i
  conversion : ∃ u, Converted r w i j f input answer inner u ∧ t = outer.after u i
  outerCall : Update m (run i j input answer) w i [.object j] (.normal outer.result) t
  count : t.heap.extra = w.heap.extra+1

theorem applied (pre : Ready r w) (obj : Holds r.realm w i e) (hook : Hook r w j f)
    (inside : numericEdit .setTime e [input] = some inner)
    (outside : numericEdit m e [.finite answer] = some outer) :
    ∃ t, Applied r w i j f m input answer inner outer t ∧ Ready r t ∧
      Holds r.realm t i (outer.slot (inner.slot e)) := by
  have measure := calculated outside
  have safe : (Epoch.finite answer).safe = true :=
    (Bool.and_eq_true_iff.mp measure.small).1
  obtain ⟨u,step,after,current⟩ := converted pre obj hook safe inside
  have change := after.after (DateTable.Holds.distinct after current) outer
  refine ⟨_,⟨DateTable.invoked pre measure.listed obj.node,⟨u,step,rfl⟩,
    Update.normal obj.slot measure.positive (single measure.positive step.execution) measure.operation,
    ?_⟩,change,DateTable.held current measure.valid⟩
  rw [(outer.frame u i).1]
  exact step.counter

end JsProof.Test262.DateHook
