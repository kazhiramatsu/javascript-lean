import JModelArrayActions

/-!
For a normal sort the measured count is both the exact visit budget and
the number of writes and deletions. Values pass from collection to the
stable permutation in the same heap. Every write is a new VM action.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.SortPhases
open Flow Objects.ArraySort
variable {S : Type} {ops : Ops S} {r : Objects.ArraySort.Request} {n : Nat}
  {h t : Objects.Heap S} {p : Objects.ArraySort.Plan}
  {xs ys : List Objects.Value} {v : Objects.Value}

def Prepared (ops : Ops S) (h : Objects.Heap S) (r : Objects.ArraySort.Request)
    (p : Objects.Completion Objects.ArraySort.Plan) (t : Objects.Heap S) :=
  VM.Trace Linear.expansion
    (VM.start (SortSchedule.prepare (ArrayMethods.range ops.range) ops r) h)
    (VM.start (.done p) t)

theorem prepared_iff {q} : Prepared ops h r q t ↔ prepare ops h r = some (q,t) :=
  Effect.Implements.trace (SortSchedule.prepare_iff (ArrayMethods.range_ok _) _)

def Collected (ops : Ops S) (p : Objects.ArraySort.Plan) (h : Objects.Heap S)
    (xs : List Objects.Value) (t : Objects.Heap S) (n : Nat) :=
  n = p.length ∧ VM.Trace Linear.expansion
    (VM.start (SortSchedule.scan (ArrayMethods.range ops.range) p 0 [] n) h)
    (VM.start (.done (.normal xs)) t)

theorem collected_iff : Collected ops p h xs t n ↔ Visits ops p h 0 [] (.normal xs,t) n := by
  unfold Collected
  rw [Effect.Implements.trace (SortSchedule.scan_iff (ArrayMethods.range_ok _) _ _ _ _),
    Objects.ArraySort.scan_iff]
  constructor
  · rintro ⟨rfl,k,hit,_⟩
    have amount := normal_count hit
    rw [Nat.sub_zero] at amount
    cases amount
    exact hit
  · intro run
    have amount := normal_count run
    rw [Nat.sub_zero] at amount
    exact ⟨amount,n,run,Nat.le_refl _⟩

def Arranged (p : Objects.ArraySort.Plan) (h : Objects.Heap S)
    (xs ys : List Objects.Value) :=
  VM.Trace Linear.expansion (VM.start (SortSchedule.arrange p.key xs) h)
    (VM.start (.done ys) h) ∧ ys.Perm xs

theorem arranged_iff : Arranged p h xs ys ↔ Ordered p.key xs ys := by
  rw [Arranged,SortSchedule.stable]
  exact ⟨fun ok => ok.1.1,fun ord => ⟨⟨ord,rfl⟩,ord.perm⟩⟩

def OrderedRun (ops : Ops S) (h : Objects.Heap S) (r : Objects.ArraySort.Request)
    (v : Objects.Value) (t : Objects.Heap S) (n : Nat) :=
  ∃ p u live xs ys, Prepared ops h r (.normal p) u ∧ Collected ops p u xs live n ∧
    Arranged p live xs ys ∧ (script p ys).length = n ∧ v = .object p.target ∧
    Series.Path (ArrayActions.Move ops.range) live (script p ys) t

theorem ordered_iff : OrderedRun ops h r v t n ↔ Executes ops h r (.normal v,t) n := by
  constructor
  · rintro ⟨_,_,_,_,_,prep,scan,order,_,rfl,path⟩
    exact .ordered (prepared_iff.mp prep) (collected_iff.mp scan) (arranged_iff.mp order)
      (RangeWalk.run_iff.mp (ArrayActions.range_iff.mpr path))
  · intro ok
    obtain ⟨p,u,live,values,result,prep,scan,order,_,writes,len,rfl,reply⟩ := normal_result ok
    exact ⟨p,u,live,values,result,prepared_iff.mpr prep,collected_iff.mpr scan,
      arranged_iff.mpr order,len,reply,ArrayActions.range_iff.mp (RangeWalk.run_iff.mpr writes)⟩

theorem threshold (ok : OrderedRun ops h r v t n) {cap result} :
    RangeWalk.Sorting ops h r cap result ↔ result = (.normal v,t) ∧ n ≤ cap := by
  rw [RangeWalk.sort_iff]
  have exec := ordered_iff.mp ok
  constructor
  · rintro ⟨other,ran,small⟩
    have same := ran.deterministic exec
    rw [same] at ran
    obtain ⟨p,_,_,_,_,start,_,_,_,_,_,size,_⟩ := normal_result exec
    obtain ⟨q,_,_,_,_,also,_,_,_,_,_,count,_⟩ := normal_result ran
    cases Option.some.inj (start.symm.trans also)
    exact ⟨same,(size.trans count.symm).symm ▸ small⟩
  · rintro ⟨rfl,limit⟩
    exact ⟨n,exec,limit⟩

theorem no_work {out} : RangeWalk.Sorting ops h r 0 out ↔ Executes ops h r out 0 := by
  rw [RangeWalk.sort_iff]
  constructor
  · rintro ⟨_,run,le⟩
    cases Nat.eq_zero_of_le_zero le
    exact run
  · exact fun run => ⟨0,run,Nat.le_refl _⟩

end JsProof.JSCert.Registered.SortPhases
