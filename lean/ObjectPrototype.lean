import ObjectPrototypeWalk

/-! ECMA-262 (2025) §10.1.2.1 for ordinary prototype chains.
Changing the edge of one receiver preserves all its fields, the other
identities and acyclicity. A repeated prototype succeeds even when the
receiver is nonextensible. Rejection preserves the complete heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Prototypes
variable {S : Type}

def replace (h : Heap S) (i : ObjectId) (o : Object) (proto : Option ObjectId) : Heap S :=
  h.setNode i {o with prototype := proto}

def set (h : Heap S) (i : ObjectId) (proto : Option ObjectId) : Option (Outcome S Bool) :=
  match h.node i with
  | none => none
  | some o =>
    if proto = o.prototype then some (.normal true,h)
    else if o.extensible then
      match walk h i proto h.nodes.length with
      | none => none
      | some true => some (.normal false,h)
      | some false => some (.normal true,replace h i o proto)
    else some (.normal false,h)

inductive Modified (h : Heap S) (i : ObjectId) (proto : Option ObjectId) : Outcome S Bool → Prop where
  | same : h.node i = some o → proto = o.prototype → Modified h i proto (.normal true,h)
  | closed : h.node i = some o → proto ≠ o.prototype → o.extensible = false →
    Modified h i proto (.normal false,h)
  | cycle : h.node i = some o → proto ≠ o.prototype → o.extensible = true → leads h proto i →
    Modified h i proto (.normal false,h)
  | change : h.node i = some o → proto ≠ o.prototype → o.extensible = true → ¬ leads h proto i →
    Modified h i proto (.normal true,replace h i o proto)

variable {h : Heap S} {i a b : ObjectId} {o : Object} {p : Option ObjectId} {out : Outcome S Bool}

theorem replace_hit (node : h.node i = some o) (p : Option ObjectId) :
    (replace h i o p).node i = some {o with prototype := p} := Heap.node_setNode node _

theorem replace_other (_node : h.node i = some o) (p : Option ObjectId) {j : ObjectId}
    (other : j ≠ i) : (replace h i o p).node j = h.node j :=
  h.node_setNode_other other {o with prototype := p}

-- Any new path must first reach the changed receiver on the old graph.
-- Its endpoint must also be reachable from the inserted edge in the old
-- graph. The characterization holds without assuming acyclicity.
theorem changed_path (node : h.node i = some o) (path : Reach (replace h i o p) a b) :
    Reach h a b ∨ ((a = i ∨ Reach h a i) ∧ leads h p b) := by
  induction path with
  | @edge x n y found proto =>
    by_cases same : x = i
    · subst x
      cases Option.some.inj ((replace_hit node p).symm.trans found)
      exact .inr ⟨.inl rfl,_,proto,.inl rfl⟩
    · rw [replace_other node p same] at found
      exact .inl (.edge found proto)
  | @step x n y z found proto _ ih =>
    by_cases same : x = i
    · subst x
      cases Option.some.inj ((replace_hit node p).symm.trans found)
      refine .inr ⟨.inl rfl,?_⟩
      exact ih.elim (fun rest => ⟨_,proto,.inr rest⟩) (fun tail => tail.2)
    · rw [replace_other node p same] at found
      rcases ih with old | ⟨atTarget | toTarget,endPath⟩
      · exact .inl (.step found proto old)
      · cases atTarget
        exact .inr ⟨.inr (.edge found proto),endPath⟩
      · exact .inr ⟨.inr (.step found proto toTarget),endPath⟩

theorem replace_acyclic (node : h.node i = some o) (safe : ¬ leads h p i)
    (acyclic : h.Acyclic) : (replace h i o p).Acyclic := by
  intro j loop
  rcases changed_path node loop with old | ⟨atTarget | toTarget,endPath⟩
  · exact acyclic j old
  · cases atTarget
    exact safe endPath
  · obtain ⟨head,start,atHead | fromHead⟩ := endPath
    · cases atHead
      exact safe ⟨_,start,.inr toTarget⟩
    · exact safe ⟨_,start,.inr (reach_trans fromHead toTarget)⟩

theorem replace_valid (node : h.node i = some o) (p : Option ObjectId) {q : Option ObjectId}
    (valid : h.Valid q) : (replace h i o p).Valid q := by
  cases q with
  | none => trivial
  | some j =>
    by_cases same : j = i
    · subst j
      exact ⟨_,replace_hit node p⟩
    · obtain ⟨n,found⟩ := valid
      exact ⟨n,(replace_other node p same).trans found⟩

theorem replace_linked (node : h.node i = some o) (valid : h.Valid p)
    (linked : h.Linked) : (replace h i o p).Linked := by
  intro j n found
  by_cases eq : j = i
  · subst j
    cases Option.some.inj ((replace_hit node p).symm.trans found)
    exact replace_valid node p valid
  · rw [replace_other node p eq] at found
    exact replace_valid node p (linked j n found)

theorem set_sound (ran : set h i p = some out) : Modified h i p out := by
  rw [set] at ran
  cases node : h.node i with
  | none => rw [node] at ran; cases ran
  | some o =>
    simp only [node] at ran
    by_cases same : p = o.prototype
    · rw [ite_eq_left same] at ran
      cases ran
      exact .same node same
    · rw [ite_eq_right same] at ran
      cases ext : o.extensible with
      | false =>
        rw [ext,ite_eq_right Bool.false_ne_true] at ran
        cases ran
        exact .closed node same ext
      | true =>
        rw [ext,ite_eq_left rfl] at ran
        cases checked : walk h i p h.nodes.length with
        | none => rw [checked] at ran; cases ran
        | some cycle =>
          rw [checked] at ran
          cases cycle with
          | false =>
            cases ran
            exact .change node same ext (fun path => Bool.noConfusion ((walk_iff checked).mpr path))
          | true =>
            cases ran
            exact .cycle node same ext ((walk_iff checked).mp rfl)

theorem set_iff (linked : h.Linked) (acyclic : h.Acyclic) (valid : h.Valid p) :
    set h i p = some out ↔ Modified h i p out := by
  refine ⟨set_sound,?_⟩
  obtain ⟨hit,seen⟩ := walk_total linked acyclic valid (Nat.le_refl _) i
  intro action
  cases action with
  | same node same => simp only [set,node,ite_eq_left same]
  | closed node ne closed => simp only [set,node,ite_eq_right ne,closed,Bool.false_eq_true,ite_false]
  | cycle node ne ext cycle =>
    have yes := (walk_iff seen).mpr cycle
    cases yes
    simp only [set,node,ite_eq_right ne,ext,ite_true,seen]
  | change node ne ext safe =>
    have no : hit = false := Bool.eq_false_iff.mpr (fun eq => safe ((walk_iff seen).mp eq))
    cases no
    simp only [set,node,ite_eq_right ne,ext,ite_true,seen]

theorem set_total (node : h.node i = some o) (linked : h.Linked) (acyclic : h.Acyclic)
    (valid : h.Valid p) : ∃ out, set h i p = some out := by
  obtain ⟨hit,seen⟩ := walk_total linked acyclic valid (Nat.le_refl _) i
  have sound := fun out => (set_iff (i := i) (out := out) linked acyclic valid).mpr
  by_cases same : p = o.prototype
  · exact ⟨_,sound _ (.same node same)⟩
  · cases ext : o.extensible with
    | false => exact ⟨_,sound _ (.closed node same ext)⟩
    | true =>
      cases hit with
      | true => exact ⟨_,sound _ (.cycle node same ext ((walk_iff seen).mp rfl))⟩
      | false =>
        exact ⟨_,sound _ (.change node same ext (fun loop => Bool.noConfusion ((walk_iff seen).mpr loop)))⟩

theorem Modified.preserves (step : Modified h i p out) (linked : h.Linked) (acyclic : h.Acyclic)
    (valid : h.Valid p) : out.2.Linked ∧ out.2.Acyclic := by
  cases step with
  | change node _ _ safe => exact ⟨replace_linked node valid linked,replace_acyclic node safe acyclic⟩
  | _ => exact ⟨linked,acyclic⟩

theorem Modified.frame (step : Modified h i p out) (node : h.node i = some o) :
    out.2.extra = h.extra ∧ (∀ j, j ≠ i → out.2.node j = h.node j) ∧
    ∃ n, out.2.node i = some n ∧ n.properties = o.properties ∧ n.extensible = o.extensible := by
  cases step with
  | change found _ _ _ =>
    cases Option.some.inj (node.symm.trans found)
    exact ⟨rfl,fun _ => replace_other node p,_,replace_hit node p,rfl,rfl⟩
  | _ => exact ⟨rfl,fun _ _ => rfl,_,node,rfl,rfl⟩

end JsProof.Objects.Prototypes
