import FlowProxyInvokeMatch

/-!
The first internal method boundary on an ordinary property search. A derivation records
every skipped node, its missing own key and the next prototype. The
last link may be live or revoked, or mark an opaque diagnostic. Lookup
must dispatch to its internal method before any search of its target.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy
open Objects (Object)

inductive First (h : Heap) (k : Key) : Nat → Nat → Nat → Prop where
  | hit {p} (stop : stops h p k = true) : First h k p p 0
  | step {i j p n} {o : Object} (ordinary : stops h i k = false)
      (node : h.node i = some o) (missing : o.own k = none)
      (parent : o.prototype = some j) (away : j ≠ 0) (rest : First h k j p n) :
      First h k i p (n+1)

variable {h : Heap} {i j p n fuel : Nat} {k : Key} {o : Object} {m : Module}
  {s t : World} {sys : Machine} {out : Reply} {v recv : Val}

theorem First.exotic_target (path : First h k i p n) : exotic h p = true := by
  induction path with
  | @hit addr stop =>
    cases t : exotic h addr with
    | true => rfl
    | false => rw [regular_lookup t] at stop; cases stop
  | step _ _ _ _ _ _ ih => exact ih

theorem First.run (path : First h k i p n) (enough : n < fuel) :
    findParent h k fuel (some i) = some p := by
  induction path generalizing fuel with
  | hit stop =>
    cases fuel with
    | zero => cases enough
    | succ => rw [findParent,ite_eq_left stop]
  | @step i j p n o ordinary node missing parent away _ ih =>
    cases fuel with
    | zero => cases enough
    | succ fuel =>
      rw [findParent,ordinary,node]
      dsimp only
      rw [missing,parent]
      have different : (some j == some 0) = false := by
        change decide (j = 0) = false
        exact decide_eq_false away
      rw [different]
      exact ih (Nat.lt_of_succ_lt_succ enough)

theorem findParent_iff :
    findParent h k fuel (some i) = some p ↔ ∃ n, n < fuel ∧ First h k i p n := by
  refine ⟨?_,fun ⟨_,lt,path⟩ => path.run lt⟩
  induction fuel generalizing i with
  | zero => intro bad; cases bad
  | succ fuel ih =>
    rw [findParent]
    cases tag : stops h i k with
    | true =>
      intro eq
      cases eq
      exact ⟨0,Nat.zero_lt_succ _,.hit tag⟩
    | false =>
      cases node : h.node i with
      | none => intro bad; cases bad
      | some o =>
        dsimp only
        cases got : o.own k with
        | some => intro bad; cases bad
        | none =>
          cases parent : o.prototype with
          | none =>
            intro bad
            change findParent h k fuel none = some p at bad
            cases fuel <;> cases bad
          | some j =>
            by_cases root : j = 0
            · subst j
              intro bad
              cases bad
            · have different : (some j == some 0) = false := by
                change decide (j = 0) = false
                exact decide_eq_false root
              rw [different]
              intro result
              obtain ⟨n,lt,rest⟩ := ih result
              exact ⟨n+1,Nat.succ_lt_succ lt,.step tag node got parent root rest⟩

theorem barrier_iff :
    barrier h i k = some p ↔ ∃ n, n ≤ h.nodes.length ∧ First h k i p n := by
  rw [barrier]
  split
  · next empty =>
      constructor
      · intro bad; cases bad
      · rintro ⟨n,_,path⟩
        have tag := path.exotic_target
        rw [no_intercept empty] at tag
        cases tag
  · rw [findParent_iff]
    exact exists_congr fun _ => and_congr Nat.lt_succ_iff Iff.rfl

theorem First.barrier_eq (path : First h k i p n) (small : n ≤ h.nodes.length) :
    barrier h i k = some p := barrier_iff.mpr ⟨n,small,path⟩

theorem First.read_iff (path : First s.heap k i p n) (small : n ≤ s.heap.nodes.length)
    (dynamic : Module.callableAt m i = none) :
    Runs sys (Act.readAt m i k) s out t ↔
      Runs sys (.send (.intercept p (.read k (.object i)))) s out t := by
  rw [Act.readAt,Runs.read_iff,readBarrier,dynamic,path.barrier_eq small]
  rfl

theorem First.write_iff (path : First s.heap k i p n) (small : n ≤ s.heap.nodes.length)
    (m : Module) :
    Runs sys (Act.writeAt m i k v) s out t ↔
      Runs sys (.send (.intercept p (.write k v (.object i) true))) s out t := by
  rw [Act.writeAt,Runs.read_iff,path.barrier_eq small]

theorem First.get_iff (path : First s.heap k i p n) (small : n ≤ s.heap.nodes.length)
    (m : Module) :
    Runs sys (Act.superReadAt m recv i k) s out t ↔
      Runs sys (.send (.intercept p (.read k recv))) s out t := by
  rw [Act.superReadAt,Runs.read_iff,path.barrier_eq small]

theorem First.set_iff (path : First s.heap k i p n) (small : n ≤ s.heap.nodes.length)
    (m : Module) :
    Runs sys (Act.superWriteAt m recv v i k) s out t ↔
      Runs sys (.send (.intercept p (.write k v recv true))) s out t := by
  rw [Act.superWriteAt,Runs.read_iff,path.barrier_eq small]

theorem First.reflect_iff (path : First s.heap k i p n) (small : n ≤ s.heap.nodes.length)
    (m : Module) :
    Runs sys (reflectSet m k v recv i) s out t ↔
      Runs sys (.send (.intercept p (.write k v recv false))) s out t := by
  rw [reflectSet,Runs.read_iff,path.barrier_eq small]

theorem First.has_iff (path : First s.heap k i p n) (small : n ≤ s.heap.nodes.length)
    (m : Module) :
    Runs sys (hasDirect m k i) s out t ↔
      Runs sys (.send (.intercept p (.has k))) s out t := by
  rw [hasDirect,Runs.read_iff,path.barrier_eq small]

theorem First.descriptor_iff {field : Objects.Properties.Field} {d : Objects.Properties.Fields}
    {answer : Exit Objects.Properties.Fields}
    (path : First s.heap field.key i p n) (small : n ≤ s.heap.nodes.length) (m : Module) :
    Runs sys (Defs.fetch m i d field) s answer t ↔
      Runs sys (Act.bind (.send (.intercept p (.has field.key))) fun present =>
        if truth present then Act.bind (Act.readAt m i field.key) (Defs.fill m d field)
        else Act.pure d) s answer t := by
  rw [Defs.fetch,Runs.read_iff,path.barrier_eq small]

theorem First.index_iff {answer : Exit Bool}
    (path : First s.heap k i p n) (small : n ≤ s.heap.nodes.length) :
    Runs sys (Callback.has i k) s answer t ↔
      Runs sys (Act.bind (.send (.intercept p (.has k))) fun b => Act.pure (truth b)) s answer t := by
  rw [Callback.has,Runs.read_iff,path.barrier_eq small]

end JsProof.Flow.Proxy
