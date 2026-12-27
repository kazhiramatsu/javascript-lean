import Test262LiveRun

/-!
Observable consequences of namespace lookup, closure capture, and
assertion evaluation. Successful checks retain the precise completion
and order of both assertion operands.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleLive

theorem export_target {db owner key target}
    (found : lookup db owner key = some (.found target)) :
    key ≠ namespaceKey ∧
    Modules.Resolves db (.query [] ⟨owner,key⟩) (.found target) := by
  unfold lookup at found
  cases h : key == namespaceKey with
  | true => rw [ite_eq_left h] at found; cases found
  | false =>
    rw [ite_eq_right (by rw [h]; decide)] at found
    refine ⟨?_,Modules.resolve_sound found⟩
    intro same
    subst key
    cases h

theorem uninitialized_export {db owner key target s writable}
    (found : lookup db owner key = some (.found target))
    (uninit : slot target s = some (.direct writable none)) :
    hasExport db owner key = some true ∧
    readExport db s owner key = some (.raised .reference) := by
  unfold hasExport readExport
  rw [found]
  refine ⟨rfl,?_⟩
  change localRead s target = _
  unfold localRead
  rw [uninit]
  rfl

theorem hidden_ambiguity {db owner key}
    (ambiguous : lookup db owner key = some .ambiguous) (s : Env) :
    hasExport db owner key = some false ∧
    readExport db s owner key = some (.value undef) := by
  unfold hasExport readExport
  rw [ambiguous]
  exact ⟨rfl,rfl⟩

theorem changes_visible {db owner key target s old}
    (found : lookup db owner key = some (.found target))
    (cell : slot target s = some (.direct true (some old))) (v : V) :
    ∃ after, readExport db s owner key = some (.value old) ∧
      setValue s target v = some (.value v,after) ∧
      readExport db after owner key = some (.value v) := by
  refine ⟨put s target (.direct true (some v)),?_,?_,?_⟩
  · unfold readExport
    rw [found]
    change localRead s target = _
    unfold localRead
    rw [cell]
    rfl
  · unfold setValue
    rw [cell]
    rfl
  · unfold readExport
    rw [found]
    change localRead _ target = _
    unfold localRead
    rw [here]
    rfl

theorem closure_write {s x old} {site : Location} (value result : Values.Datum)
    (source : slot ⟨site.owner,x⟩ s = some (.direct true (some old))) :
    invoke s site (.ordinary (.update x value result)) .apply =
      some (.value (.scalar result),put s ⟨site.owner,x⟩ (.direct true (some (.scalar value)))) := by
  rw [invoke]
  unfold setValue
  rw [source]
  rfl

theorem observes {db owner s expected left right last}
    (ok : step db owner s (.observe expected left right) = some last) :
    ∃ l mid r, eval db owner s left = some (.value l,mid) ∧
      eval db owner mid right = some (.value r,last) ∧ l.same r = expected := by
  rw [step] at ok
  obtain ⟨⟨first,mid⟩,a,next⟩ := Objects.Assign.bind_some_iff.mp ok
  cases first with
  | raised => cases next
  | value l =>
    obtain ⟨⟨second,after⟩,b,endState⟩ := Objects.Assign.bind_some_iff.mp next
    cases second with
    | raised => cases endState
    | value r =>
      change (guard (l.same r == expected) >>= fun _ => some after : Option Env) = _ at endState
      by_cases eq : l.same r = expected
      · have yes : (l.same r == expected) = true := by rw [eq]; cases expected <;> rfl
        rw [yes] at endState
        cases endState
        exact ⟨l,mid,r,a,b,eq⟩
      · have no : (l.same r == expected) = false := by
          cases expected <;> cases h : l.same r <;> first | rfl | exact False.elim (eq h)
        rw [no] at endState
        cases endState

theorem caught {db owner s expected op last}
    (ok : step db owner s (.throws expected op) = some last) :
    perform db owner s op = some (.raised expected,last) := by
  rw [step] at ok
  obtain ⟨⟨out,after⟩,actual,final⟩ := Objects.Assign.bind_some_iff.mp ok
  cases out with
  | value => cases final
  | raised e =>
    change (guard (e == expected) >>= fun _ => some after : Option Env) = _ at final
    cases same : e == expected with
    | false => rw [same] at final; cases final
    | true =>
      rw [same] at final
      cases final
      have eq : e = expected := of_decide_eq_true same
      rw [eq] at actual
      exact actual

theorem once {graph sorted} (h : exactOrder graph sorted = true) :
    Modules.distinct (sorted.map UnitSource.name) = true ∧ sorted.length = graph.length := by
  unfold exactOrder at h
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨(Bool.and_eq_true_iff.mp left).1,(Nat.eq_of_beq_eq_true right).symm⟩

end JsProof.Test262.ModuleLive
