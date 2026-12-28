import Test262DateTableExample
import ObjectDateNumericWrite

/-!
A sequence of date operations shares a table of callable methods. The
slot can change independently of the ordinary property list. A later
getTime reads the resulting slot from that same object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateTable
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateRealm (Holds Created)
variable {S : Type} {r : Table} {w t : World S} {i : ObjectId} {e : Epoch}

theorem held {a : Edit} (obj : Holds r.realm w i e) (valid : a.result.Valid) :
    Holds r.realm (a.after w i) i (a.slot e) := by
  refine ⟨?_,a.updated obj.slot,?_⟩
  · rw [(a.frame w i).1]; exact obj.node
  · cases a with
    | leave => exact obj.valid
    | store v => exact valid

structure Wrote (r : Table) (m : Method) (w : World S) (i : ObjectId)
    (values : List Epoch) (v : Epoch) (t : World S) : Prop where
  path : Invoked r m w i
  body : Update m numeric w i (values.map Epoch.value) (.normal v) t
  frame : t.heap = w.heap

theorem wrote (pre : Ready r w) (obj : Holds r.realm w i e) {m values a}
    (ok : numericEdit m e values = some a) :
    let t := a.after w i
    Wrote r m w i values a.result t ∧ Ready r t ∧ Holds r.realm t i (a.slot e) := by
  have op := calculated ok
  exact ⟨⟨invoked pre op.listed obj.node,op.run obj.slot,(a.frame w i).1⟩,
    pre.after (Holds.distinct pre obj) a,held obj op.valid⟩

structure Read (r : Table) (w : World S) (i : ObjectId) (m : Method) (e out : Epoch) : Prop where
  path : Invoked r m w i
  body : enter w (.object i) [] (getter m) = some (.normal out,w)
  fields : ReadUTC m e out

theorem read (pre : Ready r w) (obj : Holds r.realm w i e) {m out}
    (ok : readUTC m e = some out) : Read r w i m e out := by
  obtain ⟨action,data⟩ := same_heap obj.slot ok
  have good : m.listed = true := by cases data <;> rfl
  exact ⟨invoked pre good obj.node,action,data⟩

theorem time (pre : Ready r w) (obj : Holds r.realm w i e) :
    Read r w i .getTime e e := read pre obj rfl

theorem start (pre : Ready r w) {x : Dates.Input} (init : x.eval = some e) :
    ∃ i t, Construct x e ∧ Created r.realm w e i t ∧ Ready r t := by
  obtain ⟨build,valid⟩ := construct init
  obtain ⟨id,u,h⟩ := DateRealm.create pre.base valid
  exact ⟨id,u,build,h,pre.preserved h.extendsOld⟩

end JsProof.Test262.DateTable
