import ObjectForInSnapshot

/-!
An empty body and an effectful loop have identical key traces
when the first emitted own key causes one fresh declaration on the
root and all later callbacks have no effects. The changed heap is still
returned. An inherited name equal to the newly added property remains
an independent candidate on its own prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.ForIn
open JsProof.Values (Text)

variable {S : Type} {h t : Heap S} {root : ObjectId} {k q : Text} {o : Object}
  {c next : Cursor} {ks : List Text} {body : Body S}

theorem Walk.same_body (w : Walk still h c ks t)
    (noChange : ∀ name ∈ ks, body name h = some h) : Walk body h c ks t := by
  induction w with
  | done stop => exact .done stop
  | skip s _ ih => exact .skip s (ih noChange)
  | emit s first _ ih =>
    cases first
    exact .emit s (noChange _ (.head _)) (ih (fun name tail => noChange name (.tail _ tail)))

theorem first_shield (acyclic : h.Acyclic) (node : h.node root = some o)
    (absent : o.own (.string k) = none) (first : Step h (start root) (.emit q next)) :
    Shield h root k next := by
  cases first with
  | @visible id current name rest d atRoot obj list fresh own yes =>
    have same : root = id := Option.some.inj atRoot
    subst id
    have same := Option.some.inj (node.symm.trans obj)
    subst current
    intro j current
    have same : root = j := Option.some.inj current
    subst j
    refine ⟨acyclic root,fun _ => ⟨rest,rfl,fun later => ?_⟩⟩
    have present : k ∈ names o := by
      change names o = _ at list
      rw [list]
      exact .tail _ later
    have hit := (names_iff o k).mp present
    rw [absent] at hit
    cases hit

theorem insert_after_first {d}
    (acyclic : h.Acyclic) (node : h.node root = some o)
    (absent : o.own (.string k) = none) (first : Step h (start root) (.emit q next))
    (rest : Walk still h next ks h)
    (inserted : body q h = some (added h root o k d))
    (later : ∀ other, other ≠ q → body other (added h root o k d) =
      some (added h root o k d)) :
    Walk body h (start root) (q::ks) (added h root o k d) ∧
    Walk still h (start root) (q::ks) h ∧ q ∉ ks := by
  have original : Walk still h (start root) (q::ks) h := .emit first rfl rest
  have unique := (List.nodup_cons.mp original.once).1
  refine ⟨.emit first inserted ?_,original,unique⟩
  apply Walk.same_body (rest.retain (first_shield acyclic node absent first) node d)
  intro other inside
  exact later other (fun eq => unique (eq ▸ inside))

end JsProof.Objects.ForIn
