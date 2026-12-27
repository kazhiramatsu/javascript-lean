import ObjectCreate

/-!
Effectful conversion can usually change which keys are still enumerable.
Under the frame hypothesis the ordered list of committed keys is exactly
the original source's own enumerable keys. The same derived descriptors
appear in both the collection and installation judgments.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Creation
open Properties Lineage

variable {S : Type} {h t : Heap S} {src fuel : Nat} {props : Object}
  {k : Key} {hooks : Hooks S} {p : Option ObjectId}

def visible (o : Object) (k : Key) : Bool :=
  (o.own k).any Descriptor.enumerable

theorem skipped (node : h.node src = some props)
    (miss : extract hooks fuel h src k = some (.normal none,t)) :
    visible props k = false := by
  rw [visible]
  cases own : props.own k with
  | none => rfl
  | some desc =>
    cases shown : desc.enumerable with
    | false => exact shown
    | true =>
      rw [extract,node] at miss
      dsimp only at miss
      rw [own] at miss
      dsimp only at miss
      rw [ite_eq_left shown] at miss
      cases get : readDescriptor hooks.call h (.object src) (some desc) with
      | mk r s =>
        rw [get] at miss
        cases r with
        | typeError | throwValue => cases miss
        | normal attr =>
          change (toDescriptor hooks s fuel attr).map (Outcome.map some) =
            some (.normal none,t) at miss
          cases run : toDescriptor hooks s fuel attr with
          | none => rw [run] at miss; cases miss
          | some result =>
            rw [run] at miss
            obtain ⟨done,_⟩ := result
            cases done <;> cases miss

theorem keys {keys : List Key} {out : Outcome S Entries} {ds : Entries}
    (stable : Stable hooks) (scan : Collects hooks fuel src h keys out)
    (node : h.node src = some props) (normal : out.1 = .normal ds) :
    ds.map Prod.fst = keys.filter (visible props) := by
  induction scan generalizing ds with
  | nil => cases normal; rfl
  | skip miss _ ih =>
    have hidden := skipped node miss
    rw [List.filter_cons,hidden]
    exact ih (selected_kept stable miss _ _ node) normal
  | @take h key d s ks res seen _ ih =>
    obtain ⟨o,desc,_,_,atSource,own,enumerable,_,_⟩ := extracted seen
    cases Option.some.inj (atSource.symm.trans node)
    have shown : visible props key = true := by rw [visible,own]; exact enumerable
    obtain ⟨result,last⟩ := res
    cases result with
    | typeError | throwValue => cases normal
    | normal rest =>
      cases normal
      rw [List.map_cons,List.filter_cons,shown]
      exact congrArg (List.cons key) (ih (ds := rest) (selected_kept stable seen _ _ node) rfl)
  | invalid | abrupt => cases normal

theorem Creates.completed {v : Value}
    (stable : Stable hooks) (model : Creates hooks h p (some src) (.normal v,t)) :
    v = .object h.nodes.length ∧
    ∃ props ds mid after, h.node src = some props ∧
      Collects hooks (start h p).nodes.length src (start h p) props.ownKeys (.normal ds,mid) ∧
      Writes h.nodes.length mid ds (.normal v,t) ∧
      t.node h.nodes.length = some after ∧ AppliedAll (blank p) after ds ∧
      after.creationOrder = props.ownKeys.filter (visible props) := by
  cases model with
  | many node unique many =>
    cases many with
    | ready found scan writes =>
      have alloc := Heap.allocate_preserves node (blank p)
      cases Option.some.inj (alloc.symm.trans found)
      have fresh : (start h p).node h.nodes.length = some (blank p) := h.node_allocate _
      have intact := collection_kept stable scan _ _ fresh
      obtain ⟨order,valid⟩ := scan.order rfl
      obtain ⟨normal,after,final,all⟩ := writes_private intact rfl (unique.sublist order)
        valid (fun _ _ => rfl) writes
      exact ⟨Objects.Completion.normal.inj normal,_,_,_,after,node,scan,writes,final,all,
        all.order.trans (keys stable scan alloc rfl)⟩

end JsProof.Objects.Creation
