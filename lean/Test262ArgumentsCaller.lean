import Test262Unmapped
import Test262ArgumentContextSlots
import Test262LegacyCaller

/-! ECMA-262 (2025) §17.1, §§10.4.4.6–7. At creation neither kind
of arguments object has an own caller. This differs from ES5's strict
arguments object in JSCert. It also concerns a different receiver from
the second read in arguments.callee.caller. -/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.ArgumentScripts
open Objects DescriptorScripts

def callerKey := Key.string (Assignments.ascii "caller")

private def cellsAt (xs : Arrays.Slots) (n : Nat) (key : Key) : Option Descriptor :=
  ({properties := Arrays.cells n xs} : Object).own key

private theorem absent_cells (xs : Arrays.Slots) (n : Nat) (k : Key)
    (small : n + xs.length ≤ Arrays.maxLength) (nonIndex : k.arrayIndex = none) :
    cellsAt xs n k = none := by
  induction xs generalizing n with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at small
    have bound : n < Arrays.maxLength := Nat.le_trans (Nat.le_add_right _ _) small
    have tail := ih (n+1) small
    cases v with
    | none => exact tail
    | some x =>
      have ne : k ≠ Assign.indexKey n := by
        intro eq
        rw [eq,Arrays.indexKey_parses bound] at nonIndex
        cases nonIndex
      change (if k = Assign.indexKey n then some (.fresh x) else cellsAt vs (n+1) k) = none
      rw [ite_eq_right ne,tail]

theorem absent_non_index {k : Key} (vs : List V) (small : vs.length ≤ Arrays.maxLength)
    (nonIndex : k.arrayIndex = none) (other : k ≠ Assign.lengthKey) :
    (Arguments.visible root vs).own k = none := by
  rw [Arguments.visible,Object.own_put_other _ other]
  change (if k = Assign.lengthKey then some _ else cellsAt (vs.map some) 0 k) = none
  rw [ite_eq_right other]
  apply absent_cells _ _ _ _ nonIndex
  rw [Nat.zero_add,List.length_map]
  exact small

theorem no_caller (strict : Bool) (vs : List V) (f it : ObjectId)
    (small : vs.length ≤ Arrays.maxLength) :
    (withMethods strict (Arguments.visible root vs) f it).own callerKey = none := by
  rw [own_other (by decide) (by decide)]
  exact absent_non_index vs small rfl (by decide)

theorem actuals_size {h t : Store} {vs : List V} {i : ObjectId}
    (made : actuals h vs = some (.normal (.object i),t)) : vs.length ≤ Arrays.maxLength := by
  unfold actuals guard at made
  split at made
  · assumption
  · cases made

def HasSlots (m : Frame) (restricted : Bool) : Prop :=
  ∃ o f it, m.heap.node m.id = some o ∧ o.own callerKey = none ∧ f ≠ it ∧
    o.own calleeKey = some (calleeDescriptor restricted f) ∧
    o.own (.symbol 0) = some (.data (.object it) true false true)

theorem initial_slots {h : Store} {vs : List V} {i : ObjectId}
    (small : vs.length ≤ Arrays.maxLength) (node : h.node i = some (Arguments.visible root vs))
    (mode : Bool) (p : Program) (params : List V) :
    HasSlots (setup mode p params h i) mode := by
  obtain ⟨f,it,o,ne,live,callee,iterator,others⟩ := setup_properties node mode p params
  exact ⟨o,f,it,live,(others callerKey (by decide) (by decide)).trans
    (absent_non_index vs small rfl (by decide)),ne,callee,iterator⟩

theorem Entered.has_slots {strict : Bool} {p : Program} {m : Frame}
    (start : Entered strict p m) : HasSlots m strict := by
  obtain ⟨vs,i,h,_,created,rfl⟩ := start
  exact initial_slots (actuals_size created) (fresh_arguments fresh vs created).2.2.1 strict p vs

theorem non_simple_slots {p : UnmappedScripts.Call} {m : Frame}
    (start : UnmappedScripts.Entered p m) : HasSlots m true := by
  obtain ⟨x,init,i,h,_,_,created,rfl⟩ := start
  have node : (bindName h p.out .undef).node i =
      some (Arguments.visible root (x :: init.extra)) :=
    (fresh_arguments init.heap _ created).2.2.1
  exact initial_slots (actuals_size created) node true p.frame [x,init.param]

theorem escaped_slots (strict : Bool) (x : String) (vs : List V) (h : Store)
    (small : vs.length ≤ Arrays.maxLength) :
    ∃ o, (ArgumentContexts.capture strict x vs h).node h.nodes.length = some o ∧
      o.own callerKey = none := by
  obtain ⟨f,it,_,hit⟩ := ArgumentContexts.slots strict x vs h
  exact ⟨_,hit,no_caller strict vs f it small⟩

end JsProof.Test262.ArgumentScripts
