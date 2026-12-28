import ObjectArrayFlatInvoke
import ObjectArraySpeciesTrace

/-!
Successful flatMap calls always run the allocation protocol with length zero,
followed by a depth-one mapped root frame. Every observable change to the
intermediate heaps is retained. No assumption about the result's brand.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayFlat
open Values

variable {S : Type} {o : Ops S} {species : ArraySpecies.Ops S}
  {h t : Heap S} {fn self : Value} {src width fuel i : Nat}

theorem created_first
    (allocation : ∀ g j n, o.callback.allocate g j n = ArraySpecies.create species g j n)
    (ok : Executes o width fuel h ⟨.flatMap fn self,.object src⟩ (.normal (.object i),t)) :
    ∃ len u v pos,
      measure o h src = some (.normal len,u) ∧
      o.callback.callable u fn = true ∧
      ArraySpecies.Creates species u src 0 (.normal i,v) ∧
      Into o i width fuel (some ⟨fn,self⟩) (.finite 1) src v 0 len (.normal pos,t) ∧
      pos ≤ ArraySearch.limit := by
  cases ok with
  | normal input start =>
    cases input
    cases start with
    | normal measure next =>
      cases next with
      | normal configured ready =>
        obtain ⟨callable,mapped,depth,rfl⟩ := mapper_at_depth_one configured
        cases ready with
        | normal made done =>
          obtain ⟨⟨status,_⟩,into,eq⟩ := done
          cases status <;> cases eq
          rw [mapped,depth] at into
          rw [allocation] at made
          exact ⟨_,_,_,_,measure,callable,ArraySpecies.create_iff.mp made,into,
            (into_grows (Nat.zero_le _) into).2⟩

theorem at_allocation {len : Nat} {u : Heap S} {e : Value}
    (length : measure o h src = some (.normal len,u))
    (valid : o.callback.callable u fn = true)
    (abort : o.callback.allocate u src 0 = some (.throwValue e,t)) :
    invoke o width fuel h ⟨.flatMap fn self,.object src⟩ = some (.throwValue e,t) := by
  change start o width fuel (.flatMap fn self) src h = _
  rw [start,Outcome.after,length]
  dsimp only [Option.bind,Outcome.bind,configure]
  rw [ite_eq_left valid]
  exact Outcome.abort abort _

end JsProof.Objects.ArrayFlat
