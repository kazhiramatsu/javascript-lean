import Test262TemporalTableMonthSetup

/-!
Full execution of an indexed month table. The first two rows are part of
the general traversal and have no special behavior at run time.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 1400000
namespace JsProof.Test262.TemporalTable.Months
open Objects Objects.Temporal
open TemporalMonth (Live Realm New Fixed options reserved Declarations Vars)
open Literal (atTable)
variable {x : Months} {w : World S} {r : Realm}

def linked (x : Months) (w : World S) := link (w.heap.nodes.length + 1) x.rows

def populated (x : Months) (r : Realm) (w : World S) :=
  atTable r w Linked.key Linked.val (linked x w) (x.rows.map (TemporalMonth.cells r))

structure Created (x : Months) (r : Realm) (w : World S) : Prop where
  init : Literal.Fields (Init r) w.heap.nodes.length Linked.key Linked.val (linked x w)
    (w.push (TemporalMonth.empty r) none).heap (populated x r w).heap
  kept : w.extendsHeap (populated x r w)
  node : (populated x r w).heap.node w.heap.nodes.length =
    some (source r Linked.key Linked.val (linked x w))
  cells : ∀ a ∈ linked x w,
    Ready r x (populated x r w) (Enumerate.Indexed.decimal a.key,a.val)

theorem create (w : World S) (r : Realm) (ok : ValidMonths x) : Created x r w := by
  let o := source r Linked.key Linked.val (linked x w)
  refine ⟨build w r x.rows [] [] (by intro _ bad; contradiction) ok.indices
      (fun row m => (ok.rows row m).1.1),
    World.append (w.push_preserves o none) (Literal.keep _ _),Literal.present ..,?_⟩
  have len : (w.push o none).heap.nodes.length = w.heap.nodes.length + 1 := by
    change (w.heap.nodes ++ [o]).length = _
    rw [List.length_append]; rfl
  rw [linked,← len]
  exact ready r (w.push o none) x.rows (fun _ m => m)

def Executed (strict : Bool) (x : Months) (r : Realm) (w : World S) (o : Object) :=
  let id := w.heap.nodes.length
  let env := reserved x.program o id
  let initial := w.push (options r) none
  Fixed x.program id env strict ∧ initial.heap.node id = some (options r) ∧
    Created x r initial ∧ ∃ start out t,
      Declarations strict x.program env start ∧ start.locals = env.locals ∧
      Run r (Observe strict r x) (id+1) (FieldsFor Linked.key Linked.val (linked x initial))
        start (populated x r initial) out t ∧ Vars x.program out ∧ w.extendsHeap t

structure Verified (strict : Bool) (x : Months) : Prop where
  listed : x.program.target.Listed
  getter : "daysInMonth" ∈ TemporalAPI.getters x.program.kind.family.name
  valid : ValidMonths x
  execute : ∀ (S : Type) (r : Realm) (w : World S) (o : Object),
    Live r x.program w → New o → Executed strict x r w o

theorem verified (checked : x.check = true) (strict : Bool) : Verified strict x := by
  have ok := months checked
  have known := ok.known
  rw [TemporalMonth.Program.known,Bool.and_eq_true] at known
  refine ⟨TemporalBuiltin.listed known.1,TemporalGetter.member known.2,ok,?_⟩
  intro S r w o live fresh
  let id := w.heap.nodes.length
  let initial := w.push (options r) none
  have len : initial.heap.nodes.length = id+1 := by
    change (w.heap.nodes ++ [options r]).length = _
    rw [List.length_append]; rfl
  obtain ⟨start,decl,vars,locals⟩ := TemporalMonth.declare x.program id fresh strict
  have made := create initial r ok
  have kept := World.append (w.push_preserves (options r) none) made.kept
  have inc : Enumerate.Indexed.increasing Linked.key 0 (linked x initial) = true :=
    (order ..).trans ok.indices
  have small : (linked x initial).length ≤ Arrays.maxLength := by
    rw [linked,count]
    exact ok.length
  obtain ⟨out,t,loop,last⟩ := run (env:=start) (rule strict r ok) (live.tools.keep kept)
    ⟨live.keep kept,vars⟩ inc small made.node made.cells
  have ext := loop
  obtain ⟨_,_,_,_,_,_,_,_,done⟩ := ext
  rw [len] at loop
  exact ⟨(TemporalMonth.fixed _ _ _ strict).1,w.heap.node_allocate _,made,
    start,out,t,decl,locals,loop,last.2,World.append kept done⟩

theorem realized {strict : Bool} (ok : Verified strict x) :
    Executed strict x TemporalMonth.Example.realm (TemporalMonth.Example.world x.program) {} :=
  ok.execute Unit _ _ _ (TemporalMonth.Example.live _) ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.TemporalTable.Months
