import FlowCoercionAttempt
import FlowObjectMethods

/-!
IsArray uses no user-visible reads, even on a proxy chain. In a heap
where proxy targets have smaller addresses the address bound and the
Test262 heap-size bound give the same result, including revocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy
open Objects

def brands : Arrays.Brands Slots where
  array h i := isArray h i && !linked h i
  proxy := links

variable {h : Heap} {i fuel : Nat} {o : Objects.Object} {sys : Machine} {s t : World}

theorem brand_inspect (valid : brands.Ordered h) (node : h.node i = some o)
    (enough : i < fuel) :
    ∃ c, Arrays.inspect brands h i fuel = some c ∧ arrayBrand h fuel i = some (lift c) ∧
      ∀ e, c ≠ .throwValue e := by
  induction fuel generalizing i o with
  | zero => cases enough
  | succ n ih =>
    rw [Arrays.inspect,node,arrayBrand]
    dsimp only
    cases state : link h i with
    | ordinary =>
      have base : brands.array h i = isArray h i := by
        dsimp only [brands,linked]
        rw [state]; cases isArray h i <;> rfl
      have route : brands.proxy h i = .ordinary := by
        dsimp only [brands,links]; rw [state]
      rw [base,route]
      cases isArray h i with
      | true => exact ⟨.normal true,rfl,rfl,fun e bad => by cases bad⟩
      | false => exact ⟨.normal false,rfl,rfl,fun e bad => by cases bad⟩
    | revoked =>
      have other : brands.array h i = false := by
        dsimp only [brands,linked]
        rw [state]; cases isArray h i <;> rfl
      have route : brands.proxy h i = .revoked := by
        dsimp only [brands,links]; rw [state]
      rw [other,route]
      exact ⟨.typeError,rfl,rfl,fun e bad => by cases bad⟩
    | live pair =>
      have other : brands.array h i = false := by
        dsimp only [brands,linked]
        rw [state]
        cases isArray h i <;> rfl
      have live : brands.proxy h i = .live pair.target pair.handler := by
        dsimp only [brands,links]
        rw [state]
      obtain ⟨lt,p,node'⟩ := valid i o _ _ node other live
      have next := ih node' (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ enough))
      rw [other,live]; exact next

theorem array_match (valid : brands.Ordered h) (node : h.node i = some o) :
    ∃ c, Arrays.classify brands h (.object i) h.nodes.length = some c ∧
      arrayBrand h (i+1) i = some (lift c) ∧ ∀ e, c ≠ .throwValue e := by
  obtain ⟨c,one,hit,safe⟩ := brand_inspect valid node (Nat.lt_succ_self i)
  obtain ⟨d,two,_⟩ := brand_inspect valid node (Objects.Heap.node_lt node)
  have same := (Arrays.inspect_sound one).deterministic (Arrays.inspect_sound two)
  cases same
  exact ⟨c,two,hit,safe⟩

theorem array_agrees (valid : brands.Ordered s.heap) (node : s.heap.node i = some o) :
    Agrees sys (array s.heap i) s (Arrays.isArray brands s.heap (.object i)) := by
  obtain ⟨c,observed,hit,_⟩ := array_match valid node
  rw [Arrays.isArray,observed,array,hit]
  exact Runs.done

theorem array_iff {r : Exit Bool} (valid : brands.Ordered s.heap)
    (node : s.heap.node i = some o) :
    Runs sys (array s.heap i) s r t ↔
      ∃ c, Arrays.Classifies brands s.heap (.object i) c ∧ r = lift c ∧ t = s := by
  obtain ⟨c,observed,hit,_⟩ := array_match valid node
  have actual := Arrays.classify_sound observed
  have one : Runs sys (array s.heap i) s (lift c) s := by
    rw [array,hit]
    exact Runs.done
  constructor
  · intro run
    exact ⟨c,actual,run.deterministic one⟩
  · rintro ⟨d,other,rfl,rfl⟩
    cases actual.deterministic other
    exact one

end JsProof.Flow.Proxy
