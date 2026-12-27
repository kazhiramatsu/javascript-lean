import Test262DynamicActiveRun

/-!
The three notifications may reach the promise store in any order. The proof works with arbitrary triples. Exhaustiveness is a theorem about the list permutation relation, independent of any engine's observed scheduling choices.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicTiming
inductive Order where
  | abc | acb | bac | bca | cab | cba
  deriving Repr

def list {α : Type} (a b c : α) : Order → List α
  | .abc => [a,b,c]
  | .acb => [a,c,b]
  | .bac => [b,a,c]
  | .bca => [b,c,a]
  | .cab => [c,a,b]
  | .cba => [c,b,a]

theorem ordered {α : Type} (a b c : α) (o : Order) :
    List.Perm (list a b c o) [a,b,c] := by
  cases o with
  | abc => exact List.Perm.refl _
  | acb => exact .cons _ (List.Perm.swap b c [])
  | bac => exact .swap a b _
  | bca => exact (List.Perm.cons b (List.Perm.swap a c [])).trans (List.Perm.swap a b _)
  | cab => exact (List.Perm.swap a c [b]).trans (List.Perm.cons _ (List.Perm.swap b c []))
  | cba =>
    exact (List.Perm.cons c (List.Perm.swap a b [])).trans ((List.Perm.swap a c [b]).trans (List.Perm.cons _ (List.Perm.swap b c [])))

theorem two {α : Type} {x y : α} {xs : List α} (ok : List.Perm xs [x,y]) :
    xs = [x,y] ∨ xs = [y,x] := by
  cases xs with
  | nil => cases ok.length_eq
  | cons a xs =>
    have h := ok.mem_iff.mp (List.Mem.head xs)
    cases h with
    | head =>
      have single : List.Perm xs [y] := List.Perm.cons_inv ok
      exact .inl (congrArg (List.cons x) (List.perm_singleton.mp single))
    | tail _ later =>
      cases later with
      | head =>
        have single : List.Perm xs [x] := List.Perm.cons_inv (ok.trans (List.Perm.swap y x []))
        exact .inr (congrArg (List.cons y) (List.perm_singleton.mp single))
      | tail _ impossible => cases impossible

theorem exhaustive {α : Type} {a b c : α} {xs : List α} (ok : List.Perm xs [a,b,c]) :
    ∃ o, xs = list a b c o := by
  cases xs with
  | nil => cases ok.length_eq
  | cons x xs =>
    have h := ok.mem_iff.mp (List.Mem.head xs)
    cases h with
    | head =>
      rcases two (List.Perm.cons_inv ok) with rfl | rfl
      · exact ⟨.abc,rfl⟩
      · exact ⟨.acb,rfl⟩
    | tail _ later =>
      cases later with
      | head =>
        have rest : List.Perm xs [a,c] := List.Perm.cons_inv (ok.trans (ordered a b c .bac).symm)
        rcases two rest with rfl | rfl
        · exact ⟨.bac,rfl⟩
        · exact ⟨.bca,rfl⟩
      | tail _ endList =>
        cases endList with
        | head =>
          have rest : List.Perm xs [a,b] := List.Perm.cons_inv (ok.trans (ordered a b c .cab).symm)
          rcases two rest with rfl | rfl
          · exact ⟨.cab,rfl⟩
          · exact ⟨.cba,rfl⟩
        | tail _ impossible => cases impossible

end JsProof.Test262.DynamicTiming
