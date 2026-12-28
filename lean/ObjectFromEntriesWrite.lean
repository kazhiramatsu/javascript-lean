import ObjectDefineOwn

/-! ECMA-262 2025 §§7.3.6 and 20.1.2.7. The Object.fromEntries
adder uses an own data property with all three Boolean flags true.
There is no inherited setter dispatch, including for __proto__. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.FromEntries
open Properties (Applied define define_iff Fields)

variable {S : Type} {h t : Heap S} {i : ObjectId} {k : Key} {v : Value}

def create (h : Heap S) (i : ObjectId) (k : Key) (v : Value) : Outcome S Value :=
  match h.node i with
  | none => (.typeError,h)
  | some o =>
    match define o k (.full (.fresh v)) with
    | none => (.typeError,h)
    | some n => (.normal .undef,h.setNode i n)

def Created (h : Heap S) (i : ObjectId) (k : Key) (v : Value) (t : Heap S) :=
  ∃ o n, h.node i = some o ∧ Applied o k (.full (.fresh v)) n ∧ h.setNode i n = t

theorem create_iff : create h i k v = (.normal .undef,t) ↔ Created h i k v t := by
  unfold create
  constructor
  · intro ok
    cases hit : h.node i with
    | none => rw [hit] at ok; cases ok
    | some o =>
      rw [hit] at ok
      dsimp only at ok
      cases write : define o k (.full (.fresh v)) with
      | none => rw [write] at ok; cases ok
      | some n =>
        rw [write] at ok
        cases ok
        exact ⟨o,n,hit,define_iff.mp write,rfl⟩
  · rintro ⟨o,n,hit,step,rfl⟩
    rw [hit]
    dsimp only
    rw [define_iff.mpr step]

theorem first (hit : h.node i = some o) (extensible : o.extensible = true)
    (absent : o.own k = none) :
    create h i k v = (.normal .undef,h.setNode i (o.put k (.fresh v))) := by
  apply create_iff.mpr
  refine ⟨o,_,hit,define_iff.mp ((Properties.create_iff absent).mpr ?_),rfl⟩
  exact ⟨Properties.full_valid _,extensible,by rw [Properties.full_complete]⟩

theorem Created.effect (ok : Created h i k v t) :
    ∃ o n, h.node i = some o ∧ t.node i = some n ∧
      n.own k = some (.fresh v) ∧ n.prototype = o.prototype ∧
      (∀ q, q ≠ k → n.own q = o.own q) ∧
      (∀ j, j ≠ i → t.node j = h.node j) ∧
      n.creationOrder = (if (o.own k).isSome then o.creationOrder else o.creationOrder ++ [k]) := by
  obtain ⟨o,n,hit,step,rfl⟩ := ok
  refine ⟨o,n,hit,Heap.node_setNode hit _,?_,step.frame.1,step.frame.2.2,
    fun _ ne => Heap.node_setNode_other _ ne _,step.ordered⟩
  have applied := define_iff.mpr step
  cases prior : o.own k with
  | none =>
    have new := (Properties.create_iff prior).mp applied
    rw [← new.2.2,Properties.full_complete]
    exact Object.own_put ..
  | some old =>
    have new := (Properties.update_iff prior).mp applied
    rw [← new.2.2,Properties.full_merge]
    exact Properties.install_own ..

end JsProof.Objects.FromEntries
