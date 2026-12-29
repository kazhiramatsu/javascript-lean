import Test262TemporalTableYearExecute

/-!
A complete year table, including the unused options literal, all ordinary
property definitions, both iterator levels, the final done result and the
state that remains in Script globals. The statement holds for any clean
realm satisfying the specified slot assumptions.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.TemporalTable.Years
open Objects Objects.Temporal
open TemporalMonth (Realm Declare year options)
open TemporalLex (Tokens)
variable {p : Program}

def Executed (strict : Bool) (p : Program) (r : Realm) (w : World S) (o : Object) :=
  let id := w.heap.nodes.length
  let env := reserved p id o
  let initial := w.push (options r) none
  let start := initial.push (table r p.rows) none
  initial.heap.node id = some (options r) ∧
    Literal.Fields Init (id+1) Row.year Row.value p.rows
      (initial.push (TemporalMonth.empty r) none).heap start.heap ∧
    ∃ u v out t, Declare strict env year u ∧ Declare strict u days v ∧
      Fixed strict p id v ∧
      Run r (Observe strict r p) (id+1) (FieldsFor Row.year Row.value p.rows) v start out t ∧
      Fixed strict p id out ∧ Vars p id out ∧ w.extendsHeap t

structure Verified (strict : Bool) (p : Program) : Prop where
  valid : Valid p
  execute : ∀ (S : Type) (r : Realm) (w : World S) (o : Object),
    Live r p w → New o → Executed strict p r w o

theorem verified (h : p.check = true) (strict : Bool) : Verified strict p := by
  have ok := valid h
  refine ⟨ok,?_⟩
  intro S r w o live fresh
  let id := w.heap.nodes.length
  let initial := w.push (options r) none
  have len : initial.heap.nodes.length = id+1 := by
    change (w.heap.nodes ++ [options r]).length = _
    rw [List.length_append]; rfl
  have kept := World.append (w.push_preserves (options r) none)
    (initial.push_preserves (table r p.rows) none)
  have init := build initial r p.rows [] (by intro _ bad;contradiction)
    ok.order (fun a m => (ok.each a m).2.1)
  obtain ⟨u,v,first,second,vars⟩ := declare strict p id fresh
  obtain ⟨out,t,loop,last⟩ := run (env:=v) (i:=initial.heap.nodes.length) (rule strict r id ok) (live.tools.keep kept)
    ⟨live.keep kept,vars⟩ ok.order ok.small (initial.heap.node_allocate _)
    (fun a m => ⟨a,m,rfl⟩)
  have ext := loop
  obtain ⟨_,_,_,_,_,_,_,_,done⟩ := ext
  rw [len] at init loop
  exact ⟨w.heap.node_allocate _,init,u,v,out,t,first,second,fixed strict vars,loop,
    fixed strict last.2,last.2,World.append kept done⟩

theorem realized {strict : Bool} (ok : Verified strict p) :
    Executed strict p TemporalMonth.Example.realm (Example.world p) {} :=
  ok.execute Unit _ _ _ (Example.live _) ⟨rfl,rfl,rfl⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens}
    (raw : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : p.check = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ raw comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalTable.Years
