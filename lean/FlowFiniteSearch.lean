import ObjectRules

/-!
A successful ordinary property search always has a replay with at most
one lookup per heap node. No assumption about unreachable cycles or
dangling links is needed. The shortest remaining lookup cost decreases
along the actual search and so its path cannot revisit a node.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.FiniteSearch
open Objects

variable {S : Type} {h : Heap S} {i j : ObjectId} {k : Key} {n m : Nat}
  {o : Object} {hit : Option Found}

private def pool : Nat → List ObjectId
  | 0 => []
  | n+1 => n :: pool n

private theorem pool_size (n : Nat) : (pool n).length = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

private theorem allocated (lt : i < n) : i ∈ pool n := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with smaller | rfl
    · exact .tail _ (ih smaller)
    · exact .head _

private def spend (i : ObjectId) : List ObjectId → List ObjectId
  | [] => []
  | a::xs => if a = i then xs else a :: spend i xs

private theorem spend_size {xs : List ObjectId} (inside : i ∈ xs) :
    (spend i xs).length + 1 = xs.length := by
  induction xs with
  | nil => cases inside
  | cons a xs ih =>
    rw [spend]
    split
    · rfl
    next ne =>
      exact congrArg Nat.succ (ih ((List.mem_cons.mp inside).resolve_left (Ne.symm ne)))

private theorem retain {xs : List ObjectId} (ne : j ≠ i) (mem : j ∈ xs) :
    j ∈ spend i xs := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rw [spend]
    split
    next eq => subst a; exact (List.mem_cons.mp mem).resolve_left ne
    next =>
      cases mem with
      | head => exact .head _
      | tail _ rest => exact .tail _ (ih rest)

structure Shortest (h : Heap S) (i : ObjectId) (k : Key) (n : Nat) (hit : Option Found) : Prop where
  steps : Search h i k n hit
  minimal : ∀ {m other}, Search h i k m other → n ≤ m

theorem one (ok : Search h i k 1 hit) : Shortest h i k 1 hit := by
  refine ⟨ok,?_⟩
  intro m other run
  cases m with
  | zero => cases run
  | succ => exact Nat.succ_le_succ (Nat.zero_le _)

theorem via (node : h.node i = some o) (absent : o.own k = none) (parent : o.prototype = some j)
    (prior : Shortest h j k n hit) : Shortest h i k (n+1) hit := by
  refine ⟨.parent node absent parent prior.steps,?_⟩
  intro m other run
  cases run with
  | own got found =>
    cases Option.some.inj (node.symm.trans got)
    rw [absent] at found
    cases found
  | missing got _ last =>
    cases Option.some.inj (node.symm.trans got)
    rw [parent] at last
    cases last
  | parent got _ up rest =>
    cases Option.some.inj (node.symm.trans got)
    cases Option.some.inj (parent.symm.trans up)
    exact Nat.succ_le_succ (prior.minimal rest)

theorem shortest (ok : Search h i k n hit) : ∃ m, Shortest h i k m hit := by
  induction ok with
  | own node found => exact ⟨1,one (.own node found)⟩
  | missing node absent last => exact ⟨1,one (.missing node absent last)⟩
  | parent node absent up _ ih =>
    obtain ⟨m,prior⟩ := ih
    exact ⟨_,via node absent up prior⟩

private theorem fits (ok : Shortest h i k n hit) (remaining : List ObjectId)
    (available : ∀ {j m other}, Shortest h j k m other → m ≤ n → j ∈ remaining) :
    n ≤ remaining.length := by
  have steps := ok.steps
  induction steps generalizing remaining with
  | own node found =>
    rw [← spend_size (available ok (Nat.le_refl _))]
    exact Nat.le_trans (ok.minimal (.own (n:=0) node found)) (Nat.succ_le_succ (Nat.zero_le _))
  | missing node absent last =>
    rw [← spend_size (available ok (Nat.le_refl _))]
    exact Nat.le_trans (ok.minimal (.missing (n:=0) node absent last)) (Nat.succ_le_succ (Nat.zero_le _))
  | @parent i o k j n hit node absent up tail ih =>
    have inside := available ok (Nat.le_refl _)
    have next : Shortest h j k n hit :=
      ⟨tail,fun {_ _} less => Nat.le_of_succ_le_succ (ok.minimal (.parent node absent up less))⟩
    rw [← spend_size inside]
    apply Nat.succ_le_succ
    apply ih next
    intro l m other there small
    refine retain ?_ (available there (Nat.le.step small))
    intro eq
    subst l
    exact Nat.not_succ_le_self n (Nat.le_trans (ok.minimal there.steps) small)

theorem bound (ok : Shortest h i k n hit) : n ≤ h.nodes.length := by
  have enough : n ≤ (pool h.nodes.length).length := by
    apply fits ok
    intro j m other found _
    apply allocated
    cases found.steps with
    | own node _ | missing node _ _ | parent node _ _ _ => exact Heap.node_lt node
  rw [pool_size] at enough
  exact enough

theorem replay (ok : Search h i k n hit) : Search h i k h.nodes.length hit := by
  obtain ⟨_,proof⟩ := shortest ok
  exact proof.steps.mono (bound proof)

theorem search_iff : (∃ fuel, Search h i k fuel hit) ↔ search h i k h.nodes.length = some hit :=
  ⟨fun ⟨_,ok⟩ => (replay ok).run,fun ok => ⟨_,Objects.search_iff.mpr ok⟩⟩

theorem get {calls : Calls S} {receiver : Objects.Value} {result : Outcome S Objects.Value}
    (ok : Get calls h i k receiver n result) : Get calls h i k receiver h.nodes.length result := by
  obtain ⟨_,access,read⟩ := ok
  exact ⟨_,replay access,read⟩

end JsProof.Flow.FiniteSearch
