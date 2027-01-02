import FlowClassLineage

/-! Finite successful instanceof paths. Existential fuel expresses
    reachability without assuming a well-formed heap or a fixed bound.
    A positive check stops as soon as the target identity is reached. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PrototypeGraph
open Objects (Heap ObjectId Reach)
open Linear (Code machine effect fetch effect_of_implements)
variable {S : Type} {h : Heap S} {i j : ObjectId}

def linked (i j : ObjectId) (fuel : Nat) : Code (Heap S) Bool :=
  .read fun s => fetch (s.node i) fun o => walk j o.prototype fuel

theorem linked_iff {fuel t} :
    Runs machine (linked i j fuel) h true t ↔
      (∃ o, h.node i = some o ∧ Objects.Prototypes.walk h j o.prototype fuel = some true) ∧
      t = h := by
  rw [linked,Runs.read_iff]
  cases hit : h.node i with
  | none =>
    constructor
    · intro no; cases no
    rintro ⟨⟨_,no,_⟩,_⟩
    cases no
  | some o =>
    rw [fetch,walk_iff]
    dsimp only
    cases ran : Objects.Prototypes.walk h j o.prototype fuel with
    | none =>
      constructor
      · intro no; cases no
      rintro ⟨⟨_,same,bad⟩,_⟩
      cases same; rw [ran] at bad; cases bad
    | some b =>
      constructor
      · intro yes; cases yes; exact ⟨⟨_,rfl,ran⟩,rfl⟩
      rintro ⟨⟨_,same,ok⟩,rfl⟩
      cases same; rw [ran] at ok; cases ok; rfl

theorem finite (path : Reach h i j) :
    ∃ n o, h.node i = some o ∧ Objects.Prototypes.walk h j o.prototype n = some true := by
  induction path with
  | edge hit link =>
    exact ⟨1,_,hit,by rw [link,Objects.Prototypes.walk,ite_eq_left rfl]⟩
  | @step i a l k hit link _ ih =>
    obtain ⟨n,o,node,done⟩ := ih
    refine ⟨n+1,_,hit,?_⟩
    rw [link,Objects.Prototypes.walk]
    by_cases same : l = k
    · rw [ite_eq_left same]
    rw [ite_eq_right same,node,Option.bind_some]
    exact done

theorem reaches {t} :
    (∃ n, Runs machine (linked i j n) h true t) ↔ Reach h i j ∧ t = h := by
  constructor
  · rintro ⟨_,ran⟩
    obtain ⟨⟨o,node,yes⟩,rfl⟩ := linked_iff.mp ran
    exact ⟨(Objects.Lineage.reach_iff node).mpr ((Objects.Prototypes.walk_iff yes).mp rfl),rfl⟩
  rintro ⟨path,rfl⟩
  obtain ⟨n,seen⟩ := finite path
  exact ⟨n,linked_iff.mpr ⟨seen,rfl⟩⟩

end JsProof.Flow.PrototypeGraph
