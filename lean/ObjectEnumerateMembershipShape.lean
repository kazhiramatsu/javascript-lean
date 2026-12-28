import ObjectEnumerateMembership

/-! Match the projected names to the concrete fresh array's own data
descriptors and preserve the original receiver. A successful result
itself implies that the projected sequence fits an Array. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Enumerate

def methodOf (all : Bool) : Method := if all then .names else .enumerable .keys

def effects (all : Bool) (i : ObjectId) (o : Object) : List Event :=
  .effect (.keys i (.normal o.ownKeys)) :: (if all then [] else queries o i o.ownKeys)

variable {S : Type} {h t : Heap S} {f : Arrays.Factory S} {call : Calls S} {box : Assign.Boxing S}
  {i j : ObjectId} {o : Object} {all : Bool} {out : Trace S}

theorem ordinary_result (hit : h.node i = some o) :
    run (ordinary f call box) h (methodOf all) (.object i) =
      observed h f (stringsOf all o) (effects all i o) := by
  cases all with
  | true => exact names hit
  | false => exact keys hit

theorem materialized (hit : h.node i = some o)
    (ran : Enumerates (ordinary f call box) h (methodOf all) (.object i) out)
    (done : out.result = .normal j) :
    Created f h (stringsOf all o) j out.heap := by
  have eq := run_iff.mpr ran
  rw [ordinary_result hit,observed] at eq
  cases result : create f h (stringsOf all o) with
  | none => rw [result] at eq;cases eq
  | some pair =>
    obtain ⟨id,t⟩ := pair
    rw [result] at eq
    cases eq
    cases done
    exact created result

theorem Created.bounded {vs : List Value} (proof : Created f h vs j t) :
    vs.length ≤ Arrays.maxLength := by
  obtain ⟨o,_,built⟩ := proof.shape
  rw [Arrays.literal,List.length_map] at built
  split at built
  · assumption
  · cases built

def NamesOwned (t : Heap S) (i j : ObjectId) (o : Object) (length : Nat) : Prop :=
  t.node i = some o ∧ ∃ array, t.node j = some array ∧
    Arrays.lengthOf array = some (length,true) ∧ ∀ n, n < length →
      ∃ name, array.own (Assign.indexKey n) = some (.fresh (.primitive (.text name))) ∧
        (o.own (.string name)).isSome = true

theorem projected_names (hit : h.node i = some o)
    (ran : Enumerates (ordinary f call box) h (methodOf all) (.object i) out)
    (done : out.result = .normal j) :
    NamesOwned out.heap i j o (stringsOf all o).length := by
  have made := materialized hit ran done
  obtain ⟨array,node,_,len,_⟩ := made.length
  refine ⟨made.preserves hit,array,node,len,?_⟩
  intro n lt
  obtain ⟨u,atNode,read⟩ := made.index n (Nat.lt_of_lt_of_le lt made.bounded)
  have eq := Option.some.inj (atNode.symm.trans node)
  subst u
  obtain ⟨name,got,owned⟩ := owned_at lt
  rw [got] at read
  exact ⟨name,read,owned⟩

theorem exists_result (hit : h.node i = some o) (small : o.ownKeys.length ≤ Arrays.maxLength) :
    ∃ out j, Enumerates (ordinary f call box) h (methodOf all) (.object i) out ∧
      out.result = .normal j ∧ NamesOwned out.heap i j o (stringsOf all o).length := by
  have size : (stringsOf all o).length ≤ Arrays.maxLength :=
    Nat.le_trans (filtered_limit _) small
  obtain ⟨j,u,built⟩ := create_small f h size
  let out : Trace S := ⟨.normal j,u,effects all i o ++ [.array (stringsOf all o) j]⟩
  have ran : Enumerates (ordinary f call box) h (methodOf all) (.object i) out := by
    apply run_iff.mp
    rw [ordinary_result hit,observed,built]
    rfl
  exact ⟨out,j,ran,rfl,projected_names hit ran rfl⟩

end JsProof.Objects.Enumerate
