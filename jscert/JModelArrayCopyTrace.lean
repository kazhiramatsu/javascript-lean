import JModelArrayRangeWalk
import Test262ArrayCopy

/-!
Select a range operation or toSorted from the decoded method.
Both alternatives run their original schedulers in the heap VM.
A successful copy is fresh relative to this call's input and has
the ordinary array prototype and an actual length descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CopyTrace
open Flow Test262 Test262.ArrayCopy
open IteratorCells (Memory Elements literal)
open IteratorCells.Id (arrayProto)
variable {ops : Objects.ArrayRange.Ops IteratorCells.State} {h t : Memory}
  {m : ArrayCopy.Method} {receiver : Objects.Value} {args : List Objects.Value}
  {out : Objects.Outcome IteratorCells.State Objects.Value}
  {c : ArrayCopy.Call} {i : Objects.ObjectId} {xs : Elements}

def code (ops : Objects.ArrayRange.Ops IteratorCells.State) (m : ArrayCopy.Method)
    (receiver : Objects.Value) (args : List Objects.Value) :
    Linear.Code Memory (Objects.Completion Objects.Value) :=
  match m.range with
  | some method => RangeSchedule.invoke (ArrayMethods.range ops) ⟨method,receiver,args⟩ 16
  | none =>
    match args with
    | [] => SortSchedule.invoke (ArrayMethods.range ops) (sorting ops) ⟨.toSorted,receiver,.undef⟩ 16
    | _ :: _ => .blocked "unsupported comparator"

def Invoke (ops : Objects.ArrayRange.Ops IteratorCells.State) (h : Memory) (m : ArrayCopy.Method)
    (receiver : Objects.Value) (args : List Objects.Value)
    (out : Objects.Outcome IteratorCells.State Objects.Value) :=
  VM.Trace Linear.expansion (VM.start (code ops m receiver args) h)
    (VM.start (.done out.1) out.2)

theorem invoke_iff : Invoke ops h m receiver args out ↔ Invoked ops h m receiver args out := by
  unfold Invoke code Invoked
  cases m.range with
  | some method => exact ArrayMethods.range_iff
  | none =>
    cases args with
    | nil =>
      exact (RangeWalk.sort_iff (sort := sorting ops)).trans
        ⟨fun hit => ⟨rfl,hit⟩,And.right⟩
    | cons =>
      rw [VM.execution_iff]
      constructor
      · intro blocked; cases blocked
      · rintro ⟨impossible,_⟩; cases impossible

def Output (ops : Objects.ArrayRange.Ops IteratorCells.State) (h : Memory)
    (c : ArrayCopy.Call) (receiver : Objects.Value) (i : Objects.ObjectId) (t : Memory) :=
  Invoke ops h c.method receiver c.values (.normal (.object i),t) ∧
    t.extra.bad = false ∧ arrayResult h i t = true ∧ h.node i = none ∧
    ∃ o len, t.node i = some o ∧ o.prototype = some arrayProto ∧ Objects.Arrays.lengthOf o = some len

theorem output_iff : Output ops h c receiver i t ↔ Produced ops h c receiver i t := by
  constructor
  · rintro ⟨run,valid,ok,_⟩
    exact ⟨invoke_iff.mp run,valid,ok⟩
  · intro ok
    obtain ⟨fresh,o,node,proto⟩ := ArrayCopy.identity ok
    obtain ⟨ran,valid,result⟩ := ok
    refine ⟨invoke_iff.mpr ran,valid,result,fresh,o,?_⟩
    unfold arrayResult at result
    rw [node] at result
    have length : (Objects.Arrays.lengthOf o).isSome = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp result).2).2
    cases read : Objects.Arrays.lengthOf o with
    | none => rw [read] at length; cases length
    | some len => exact ⟨len,node,proto,rfl⟩

theorem schedule {method} (ok : Output ops h c receiver i t)
    (range : c.method.range = some method) :
    ∃ p u, RangeWalk.Ready ops h ⟨method,receiver,c.values⟩ p u ∧
      p.answer = .object i ∧ RangeWalk.Run ops u p.script (.normal (),t) ∧ p.script.length ≤ 16 := by
  have hit := invoke_iff.mp ok.1
  rw [Invoked,range] at hit
  obtain ⟨_,exec,room⟩ := hit
  obtain ⟨p,u,prep,eq,steps,rfl⟩ := Objects.ArrayRange.success exec
  exact ⟨p,u,RangeWalk.ready_iff.mpr prep,eq.symm,RangeWalk.run_iff.mpr steps,room⟩

theorem sorted (ok : Output ops h c receiver i t) (method : c.method.range = none) :
    ∃ p u live values ordered,
      Objects.ArraySort.prepare (sorting ops) h ⟨.toSorted,receiver,.undef⟩ = some (.normal p,u) ∧
      Objects.ArraySort.Visits (sorting ops) p u 0 [] (.normal values,live) p.length ∧
      Objects.ArraySort.Ordered p.key values ordered ∧ ordered.Perm values ∧
      RangeWalk.Run ops live (Objects.ArraySort.script p ordered) (.normal (),t) ∧
      (Objects.ArraySort.script p ordered).length = p.length ∧ p.length ≤ 16 ∧ i = p.target := by
  have hit := invoke_iff.mp ok.1
  rw [Invoked,method] at hit
  obtain ⟨p,u,live,vs,ordered,start,reads,order,perm,write,len,room,id⟩ :=
    RangeWalk.sorted (RangeWalk.sort_iff.mpr hit.2)
  exact ⟨p,u,live,vs,ordered,start,reads,order,perm,write,len,room,Objects.Value.object.inj id⟩

def Checked (h : Memory) (i : Objects.ObjectId) (xs : Elements) :=
  ArrayCopy.compare h i xs = true ∧
    let t := (h.allocate (literal xs)).2
    ∃ n, Objects.Iteration.Indexed.size t i = some n ∧ n ≤ 16 ∧
      ∀ k, k < n → ∃ v,
        Objects.Get IteratorCells.invoke t i (Objects.Assign.indexKey k) (.object i)
          t.nodes.length (.normal v,t) ∧
        Objects.Get IteratorCells.invoke t h.nodes.length (Objects.Assign.indexKey k)
          (.object h.nodes.length) t.nodes.length (.normal v,t)

theorem checked_iff : Checked h i xs ↔ ArrayCopy.compare h i xs = true := by
  constructor
  · exact And.left
  · intro yes
    obtain ⟨_,n,size,limit,every⟩ := compared yes
    exact ⟨yes,n,size,limit,fun _ inside => IteratorCells.matched (every _ inside) _⟩

end JsProof.JSCert.Registered.CopyTrace
