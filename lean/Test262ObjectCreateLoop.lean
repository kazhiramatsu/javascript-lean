import Test262ObjectCreateFacts

/-!
For the closed loop, no inherited key is enumerable and the body never
changes a heap node. Its independent flag is set exactly on the matching
visible string. The formula applies to any permutation of the key list.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Test262.Properties (Enumerates)
variable {h t : World} {n id : Nat} {k : Key} {o : Object} {x dest : String}

theorem all_at {ks : List Key} {f : Key → Bool} (all : ks.all f = true) (mem : k ∈ ks) :
    f k = true := by
  induction mem with
  | head => rw [List.all_cons,Bool.and_eq_true] at all; exact all.1
  | tail _ _ ih => rw [List.all_cons,Bool.and_eq_true] at all; exact ih all.2

theorem quiet_no_key (silent : quietChain h n (some id) = true) :
    ¬ Enumerates h id k := by
  induction n generalizing id with
  | zero => cases silent
  | succ n ih =>
    intro visited
    cases visited with
    | own found own shown =>
      rw [quietChain,found] at silent
      dsimp only at silent
      rw [Bool.and_eq_true] at silent
      obtain ⟨hidden,_⟩ := silent
      have member := (Object.mem_ownKeys _ _).mpr (by rw [own]; rfl)
      have suppressed := all_at hidden member
      change (!Creation.visible _ _) = true at suppressed
      rw [Creation.visible,own] at suppressed
      change (!Descriptor.enumerable _) = true at suppressed
      rw [shown] at suppressed
      cases suppressed
    | parent found _ proto later =>
      rw [quietChain,found] at silent
      dsimp only at silent
      rw [Bool.and_eq_true] at silent
      have rest := silent.2
      rw [proto] at rest
      exact ih rest later

theorem visible_iff {s : Text} (node : h.node id = some o)
    (quiet : quietChain h n o.prototype = true) :
    Creation.visible o (.string s) = true ↔ Enumerates h id (.string s) := by
  constructor
  · intro hit
    rw [Creation.visible] at hit
    cases own : o.own (.string s) with
    | none => rw [own] at hit; cases hit
    | some d => rw [own] at hit; exact .own node own hit
  · intro seen
    cases seen with
    | own found here shown =>
      cases Option.some.inj (found.symm.trans node)
      rw [Creation.visible,here]
      exact shown
    | parent found _ proto later =>
      cases Option.some.inj (found.symm.trans node)
      rw [proto] at quiet
      exact False.elim (quiet_no_key quiet later)

theorem assign_lookup {v : V} (ran : assign h x v = some t) (y : String) :
    t.extra.lookup y = if x = y then some v else h.extra.lookup y := by
  obtain ⟨_,changed,finish⟩ := unpack ran
  obtain ⟨_,_,put⟩ := unpack changed
  cases put
  cases finish
  by_cases eq : x = y
  · subst x
    have same : (y == y) = true := decide_eq_true (rfl : y = y)
    simp only [State.lookup,State.put,List.find?_cons,same,ite_true,Option.map_some]
  · have diff : (x == y) = false := by
      exact decide_eq_false eq
    simp only [State.lookup,State.put,List.find?_cons,diff,ite_false,eq]

def watched (o : Object) (k : Key) : List Key → Bool
  | [] => false
  | q::qs => (decide (k = q) && Creation.visible o q) || watched o k qs

theorem watched_iff {ks : List Key} :
    watched o k ks = true ↔ k ∈ ks ∧ Creation.visible o k = true := by
  induction ks with
  | nil => constructor
           · intro impossible; cases impossible
           · rintro ⟨bad,_⟩; cases bad
  | cons a ks ih =>
    rw [watched,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    constructor
    · rintro (⟨rfl,shown⟩|⟨mem,shown⟩)
      · exact ⟨.inl rfl,shown⟩
      · exact ⟨.inr mem,shown⟩
    · rintro ⟨(rfl|mem),shown⟩
      · exact .inl ⟨rfl,shown⟩
      · exact .inr ⟨mem,shown⟩

theorem visits_result {s : Text} {ks : List Key} (apart : x ≠ dest)
    (ran : visits h x dest (.string s) o ks = some t) :
    t.extra.lookup dest =
      if watched o (.string s) ks then some (flag true) else h.extra.lookup dest := by
  induction ks generalizing h with
  | nil => cases ran; rfl
  | cons item ks ih =>
    cases item with
    | symbol _ => exact ih ran
    | string name =>
      rw [visits] at ran
      obtain ⟨d,own,rest⟩ := unpack ran
      rw [watched]
      cases showKey : d.enumerable with
      | false =>
        have hidden : Creation.visible o (.string name) = false := by
          rw [Creation.visible,own]; exact showKey
        rw [hidden,Bool.and_false,Bool.false_or]
        rw [showKey] at rest
        exact ih rest
      | true =>
        rw [showKey] at rest
        obtain ⟨u,advance,rest⟩ := unpack rest
        dsimp only at rest
        by_cases eq : Key.string s = .string name
        · rw [ite_eq_left eq] at rest
          obtain ⟨v,update,walk⟩ := unpack rest
          have after := ih walk
          have shown : Creation.visible o (.string name) = true := by
            rw [Creation.visible,own]; exact showKey
          rw [decide_eq_true eq,shown]
          rw [after,assign_lookup update,ite_eq_left (rfl : dest = dest)]
          cases watched o (.string s) ks <;> rfl
        · rw [ite_eq_right eq] at rest
          have after := ih (h := u) rest
          rw [decide_eq_false eq]
          rw [after,assign_lookup advance,ite_eq_right apart]
          rfl

theorem own_keys_visible {s : Text} :
    watched o (.string s) o.ownKeys = Creation.visible o (.string s) := by
  cases shown : Creation.visible o (.string s) with
  | false =>
    cases found : watched o (.string s) o.ownKeys with
    | false => rfl
    | true =>
      have hit := (watched_iff.mp found).2
      rw [shown] at hit
      cases hit
  | true =>
    refine watched_iff.mpr ⟨(o.mem_ownKeys _).mpr ?_,shown⟩
    rw [Creation.visible] at shown
    cases own : o.own (.string s) with
    | none => rw [own] at shown; cases shown
    | some => rfl

theorem Step.enumerated {s : Text} {b : Base}
    (ok : Step h (.enumerate x b (.string s) dest) t) :
    ∃ i o, address h b = some i ∧ h.node i = some o ∧
      (Creation.visible o (.string s) = true ↔ Enumerates h i (.string s)) ∧
      t.extra.lookup dest =
        if Creation.visible o (.string s) then some (flag true) else h.extra.lookup dest := by
  have ran := ok.1
  rw [Phase,phase] at ran
  obtain ⟨i,addr,ran⟩ := unpack ran
  obtain ⟨_,_,ran⟩ := unpack ran
  obtain ⟨obj,node,ran⟩ := unpack ran
  obtain ⟨_,apart,ran⟩ := unpack ran
  obtain ⟨_,silent,ran⟩ := unpack ran
  refine ⟨i,obj,addr,node,visible_iff node (guarded silent),?_⟩
  have distinct : x ≠ dest := of_decide_eq_true (guarded apart)
  rw [visits_result distinct ran,own_keys_visible]

end JsProof.Test262.ObjectCreate
