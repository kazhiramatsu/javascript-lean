import ObjectAssignOrdinary

/-! Frame rule for arbitrary source lists. Direct writes target the chosen
receiver only. The realm supplies explicit preservation hypotheses for
boxing and accessor calls. The conclusion covers abrupt completions too. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Assign
variable {S A B X : Type} {i j : ObjectId} {o : Object}
  {call : Calls S} {box : Boxing S} {h after : Heap S}

def Request.directed (target : ObjectId) : Request A → Prop
  | .write receiver _ _ => receiver = target
  | _ => True

inductive Directed (target : ObjectId) : Plan A → Prop where
  | done : Directed target (.done value)
  | fail : Directed target .typeError
  | step {D : Type} {r : Request D} {next : D → Plan A} : r.directed target →
      (∀ x, Directed target (next x)) → Directed target (.step r next)

theorem Directed.bind {p : Plan A} {next : A → Plan B} (here : Directed i p)
    (there : ∀ x, Directed i (next x)) : Directed i (p.bind next) := by
  induction here with
  | done => exact there _
  | fail => exact .fail
  | step dir _ ih => exact .step dir ih

theorem Directed.all {action : X → Plan Unit} (ok : ∀ x, Directed i (action x)) (xs : List X) :
    Directed i (each action xs) := by
  induction xs with
  | nil => exact .done
  | cons _ _ ih => exact (ok _).bind (fun _ => ih)

theorem directed_key (i j : ObjectId) (k : Key) : Directed i (copyKey i j k) := by
  refine .step trivial ?_
  intro d
  unfold afterOwn
  split
  · exact .step trivial (fun _ => .step rfl (fun b => by cases b <;> constructor))
  · exact .done

theorem directed_object (i j : ObjectId) : Directed i (copyObject i j) :=
  .step trivial (Directed.all (directed_key i j))

theorem directed_source (i : ObjectId) (value : Value) : Directed i (copySource i value) := by
  cases value with
  | object j => exact directed_object i j
  | symbol => exact .step trivial (directed_object i)
  | primitive d =>
    cases d with
    | null | undef => exact .done
    | _ => exact .step trivial (directed_object i)

theorem directed_target (i : ObjectId) (sources : List Value) :
    Directed i (program (.object i) sources) :=
  (Directed.all (directed_source i) sources).bind (fun _ => .done)

def CallsPreserve (call : Calls S) (j : ObjectId) (o : Object) : Prop :=
  ∀ (f : ObjectId) (receiver : Value) args (h : Heap S),
    h.node j = some o → (call f receiver args h).2.node j = some o

def BoxPreserves (box : Boxing S) (j : ObjectId) (o : Object) : Prop :=
  ∀ (h : Heap S) v (out : Outcome S ObjectId), h.node j = some o → box h v = some out → out.2.node j = some o

theorem noBox_preserves (j : ObjectId) (o : Object) :
    BoxPreserves (S := S) noBox j o := by
  intro h v out _ bad
  cases bad

private theorem protected_request {r : Request A} {result : Completion A}
    (step : r.invoke (ordinary call box) h = some (result,after))
    (direct : r.directed i) (other : j ≠ i) (guarded : CallsPreserve call j o)
    (boxed : BoxPreserves box j o) (node : h.node j = some o) : after.node j = some o := by
  cases r with
  | box v => exact boxed h v _ node step
  | keys source | own source =>
    simp only [Request.invoke,ordinary] at step
    obtain ⟨_,_,eq⟩ := map_some step
    cases eq
    exact node
  | read source k =>
    simp only [Request.invoke,ordinary] at step
    rcases (get_iff.mpr step).effects with ⟨_,eq⟩ | ⟨_,g,_,_,_,_,eq⟩
    · cases eq
      exact node
    · have final : after = (call g (.object source) [] h).2 := congrArg Prod.snd eq
      rw [final]
      exact guarded _ _ _ _ node
  | write target k v =>
    change target = i at direct
    cases direct
    simp only [Request.invoke,ordinary] at step
    rcases (set_iff.mpr step).effects with eq | ⟨_,commit,eq⟩ | ⟨_,_,f,_,_,_,eq⟩
    · cases eq
      exact node
    · cases eq
      obtain ⟨_,_,_,same,_,_,rfl⟩ := commit
      cases same
      rw [Heap.node_setNode_other _ other]
      exact node
    · have final : after = (call f (.object i) [v] h).2 := congrArg Prod.snd eq
      rw [final]
      exact guarded _ _ _ _ node

theorem Executes.frame {p : Plan A} {t : Trace S A}
    (exec : Executes (ordinary call box) h p t) (direct : Directed i p)
    (other : j ≠ i) (guarded : CallsPreserve call j o)
    (boxed : BoxPreserves box j o) (node : h.node j = some o) : t.heap.node j = some o := by
  induction exec with
  | done | typeError => exact node
  | failed hit | thrown hit =>
    cases direct with
    | step dir _ => exact protected_request hit dir other guarded boxed node
  | next hit _ ih =>
    cases direct with
    | step dir rest => exact ih (rest _) (protected_request hit dir other guarded boxed node)

theorem Assigns.frame {sources : List Value} {t : Trace S Value}
    (exec : Assigns (ordinary call box) h (.object i) sources t)
    (other : j ≠ i) (guarded : CallsPreserve call j o)
    (boxed : BoxPreserves box j o) (node : h.node j = some o) : t.heap.node j = some o :=
  Executes.frame exec (directed_target i sources) other guarded boxed node

end JsProof.Objects.Assign
