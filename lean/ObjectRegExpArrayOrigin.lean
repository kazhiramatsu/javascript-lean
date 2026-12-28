import ObjectRegExpEntry
import ObjectRegExpMatches
import ObjectIsArray

/-! Allocation witnesses for match results. Single hits originate from
the matcher capture constructor. Global hits return the accumulator
created before any iteration. Neither the object's prototype nor the
expected contents of an assertion supply its array brand. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpArrayResult
open RegExpCore (Materialized Committed)
open Values (Text)
variable {S : Type} {i a : ObjectId} {h t : Heap S} {s : Text}
  {ops' : RegExpExec.Ops S} {ops : RegExpUnit.Ops S} {p : RegExpCore.Code}

inductive Origin (proto : ObjectId) (i : ObjectId) (t : Heap S) : Prop where
  | single : Materialized proto text n base r (.normal (some i),t) → Origin proto i t
  | many : RegExpMatches.allocate proto base = (i,u) →
      PostTest.Within (RegExpMatches.Step execution q i) m ⟨u,0⟩ (.normal (.object i)) y →
      y.heap = t → Origin proto i t

theorem committed (done : Committed ops p s a r h (.normal (some i),t)) :
    Origin ops.arrayPrototype i t := by
  unfold Committed at done
  split at done
  · cases done with
    | normal _ yes =>
      split at yes
      · exact .single yes
      · cases yes
  · exact .single done

theorem captured (done : RegExpCore.Executed ops p h a s (.normal (some i),t)) :
    Origin ops.arrayPrototype i t := by
  cases done.2 with
  | normal _ converted =>
    cases converted with
    | normal _ chosen =>
      obtain ⟨_,_,hit⟩ := chosen
      exact committed hit

theorem returned (step : RegExpMatches.Step ops' q a x (.exit (.normal (.object i))) y) :
    a = i ∧ 0 < y.count := by
  obtain ⟨⟨c,u⟩,_,eq⟩ := step
  cases c with
  | throwValue | typeError => cases eq
  | normal v =>
    cases v with
    | some => cases eq
    | none =>
      rw [RegExpMatches.classify] at eq
      split at eq
      next => cases eq
      next ne =>
        cases eq
        exact ⟨rfl,Nat.pos_of_ne_zero ne⟩

theorem accumulator (done : PostTest.Within (RegExpMatches.Step ops' q a)
    m x (.normal (.object i)) y) : a = i ∧ 0 < y.count := by
  induction m generalizing x with
  | zero => cases done
  | succ m ih =>
    cases done with
    | stop last => exact returned last
    | next _ rest => exact ih rest

theorem collected (done : RegExpMatches.Collected ops' q proto fuel h
    (.normal (.object i),t)) : Origin proto i t := by
  unfold RegExpMatches.Collected at done
  generalize eq : RegExpMatches.allocate proto h = start at done
  obtain ⟨array,first⟩ := start
  obtain ⟨c,y,ok,final⟩ := done
  cases final
  obtain ⟨rfl,_⟩ := accumulator ok
  exact .many eq ok rfl

inductive Shape (proto : ObjectId) : Object → Prop where
  | captures : Shape proto (RegExpCore.array proto subject n r)
  | empty : Shape proto (Arrays.build (some proto) 0 [])

/-- Track only the queried allocation. Other brands cannot influence
the direct array branch of IsArray. -/
def tracked (before : Heap S) : Arrays.Brands S where
  array := fun _ j => j == before.nodes.length
  proxy := fun _ _ => .ordinary

def Classified (proto i : ObjectId) (t : Heap S) :=
  ∃ (before : Heap S) (o : Object) (created : Heap S), Shape proto o ∧ before.node i = none ∧
    before.allocate o = (i,created) ∧ created.node i = some o ∧
    Arrays.isArray (tracked before) t (.object i) = some (.normal true,t)

theorem classify (start : Origin proto i t) (existsNode : t.node i = some object) :
    Classified proto i t := by
  have made : ∃ (u : Heap S) (o : Object) (created : Heap S), Shape proto o ∧ u.allocate o = (i,created) := by
    cases start with
    | single hit =>
      cases hit with
      | found eq _ _ _ => exact ⟨_,_,_,.captures,eq⟩
    | many eq _ _ => exact ⟨_,_,_,.empty,eq⟩
  obtain ⟨u,o,_,shape,allocation⟩ := made
  have whereAt : i = u.nodes.length := (congrArg Prod.fst allocation).symm
  subst i
  refine ⟨u,o,_,shape,u.allocate_fresh o,rfl,u.node_allocate o,?_⟩
  have ordinary : (tracked u).Ordered t := by
    intro _ _ _ _ _ _ impossible
    cases impossible
  apply (Arrays.isArray_iff ordinary).mpr
  exact ⟨.array existsNode (Nat.beq_refl _),rfl⟩

end JsProof.Objects.RegExpArrayResult
