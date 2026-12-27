import ObjectIntegrityCheck

/-! Distinct keys, the order of their creation and all own descriptors
determine the property list. This permits a structural equality proof for
the optimized ordinary-object update. No equality of functions is needed. -/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Objects.Integrity

private def table (xs : List (Key × Descriptor)) : Object := { properties := xs }

private theorem table_head (k : Key) (v : Descriptor) (xs : List (Key × Descriptor)) :
    (table ((k,v)::xs)).own k = some v := by
  change (if k = k then some v else (table xs).own k) = _
  rw [ite_eq_left rfl]

private theorem table_tail {k j : Key} (d : Descriptor) (xs : List (Key × Descriptor)) (ne : j ≠ k) :
    (table ((k,d)::xs)).own j = (table xs).own j := by
  change (if j = k then some d else (table xs).own j) = _
  rw [ite_eq_right ne]

private theorem same_properties {xs ys : List (Key × Descriptor)}
    (unique : (xs.map Prod.fst).Nodup) (keys : xs.map Prod.fst = ys.map Prod.fst)
    (look : ∀ k ∈ xs.map Prod.fst, (table xs).own k = (table ys).own k) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => cases keys
  | cons entry xs ih =>
    obtain ⟨k,d⟩ := entry
    cases ys with
    | nil => cases keys
    | cons other ys =>
      obtain ⟨j,e⟩ := other
      rw [List.map_cons,List.nodup_cons] at unique
      rw [List.map_cons,List.map_cons] at keys
      obtain ⟨same,rest⟩ := List.cons.inj keys
      change k = j at same
      cases same
      have value := look k (.head _)
      rw [table_head,table_head] at value
      cases value
      have tail : xs = ys := by
        apply ih unique.2 rest
        intro q member
        have ne : q ≠ k := by
          intro same
          subst q
          exact unique.1 member
        have eq := look q (.tail _ member)
        rw [table_tail _ _ ne,table_tail _ _ ne] at eq
        exact eq
      rw [tail]

theorem equal {a b : Object} (unique : a.Unique) (proto : a.prototype = b.prototype)
    (ext : a.extensible = b.extensible) (order : a.creationOrder = b.creationOrder)
    (same : ∀ k, a.own k = b.own k) : a = b := by
  obtain ⟨p,e,xs⟩ := a
  obtain ⟨q,f,ys⟩ := b
  have eq : xs = ys := same_properties unique order (fun k _ => same k)
  change p = q at proto
  change e = f at ext
  cases proto; cases ext; cases eq; rfl

end JsProof.Objects.Integrity
