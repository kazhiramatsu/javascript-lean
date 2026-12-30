import ObjectArrayLiteralIterator

/-!
Each successful values-iterator step with passive reads preserves every prior node, including the records referenced by the source array. This holds through arbitrary finite iteration, independently of a source program.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Indexed.Literal
variable {S : Type} {p : Layout} {w z : World S}

theorem passive_step {out : Answer S} (st : Step (plain p) w out)
    (kind : w.cursor.kind = .value) : out.2.cursor.kind = .value ∧
    ∀ id o, w.heap.node id = some o → out.2.heap.node id = some o := by
  cases st with
  | completed _ => exact ⟨kind,(emitted p w .undef true).2.2.2.1⟩
  | exhausted _ measured _ _ =>
    unfold plain at measured
    obtain ⟨_,_,eq⟩ := Assign.map_some measured
    cases eq
    exact ⟨kind,(emitted p (stopped w) .undef true).2.2.2.1⟩
  | @emit a len u val t _ measured _ _ picked =>
    unfold plain at measured
    obtain ⟨_,_,eq⟩ := Assign.map_some measured
    cases eq
    have read := select_iff.mpr picked
    rw [kind,select] at read
    unfold plain at read
    obtain ⟨v,_,eq⟩ := Assign.map_some read
    cases eq
    exact ⟨kind,(emitted p (advance w w.cursor.index) val false).2.2.2.1⟩

theorem passive_rows {xs} (steps : Collected (plain p) w xs z)
    (kind : w.cursor.kind = .value) :
    ∀ id o, w.heap.node id = some o → z.heap.node id = some o := by
  induction steps with
  | stop step _ => exact (passive_step step kind).2
  | more step _ _ _ ih =>
    obtain ⟨mode,same⟩ := passive_step step kind
    exact fun id o node => ih mode id o (same _ _ node)

end JsProof.Objects.Iteration.Indexed.Literal
