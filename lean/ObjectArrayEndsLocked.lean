import ObjectArrayEdit

/-!
Mutating a receiver in an inherited getter or setter may make the final
Set(length, ..., true) fail. A successful first action remains visible.
This lemma applies to any operations and state, not just sparse arrays.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayEnds.Locked
open Values

variable {S : Type} {ops : ArrayEdit.Ops S} {h t u g : Heap S} {m : Method}
  {v : Value} {args : List Value} {p : Plan} {a : ArrayEdit.Action} {i n : Nat}

def pair (a : ArrayEdit.Action) (i n : Nat) := [a,.resize i n]

theorem script_remove {i : Nat} {v : Value} :
    (remove i 0 0 v).script = pair (.erase i 0) i 0 := rfl

theorem script_insert {i : Nat} {v : Value} :
    (insert i 0 0 [v]).script = pair (.put i 0 v) i 1 := rfl

theorem blocked
    (prepared : prepare ops h m v args = some (.normal p,t))
    (jobs : p.script = pair a i n)
    (first : a.perform ops t = some (.normal (),u))
    (last : ops.put u i Assign.lengthKey (ArrayCallback.indexValue n) = some (.typeError,g)) :
    ArrayUpdate.Executes ops h ⟨.ends m,v,args⟩ (.typeError,g) 2 := by
  have steps : ArrayEdit.Steps ops t p.script ⟨.typeError,g,pair a i n⟩ := by
    rw [jobs]
    have stop : ArrayEdit.Steps ops u [.resize i n] ⟨.typeError,g,[.resize i n]⟩ :=
      .typeError (a := .resize i n) last
    exact .more first stop
  have exec := ArrayUpdate.Executes.ready (ArrayUpdate.ends_setup.mpr prepared) steps
  change ArrayUpdate.Executes ops h _ (.typeError,g) p.script.length at exec
  rw [jobs] at exec
  exact exec

theorem preserved
    (prepared : prepare ops h m v args = some (.normal p,t))
    (jobs : p.script = pair a i n)
    (first : a.perform ops t = some (.normal (),u))
    (last : ops.put u i Assign.lengthKey (ArrayCallback.indexValue n) = some (.typeError,u)) :
    ArrayUpdate.invoke ops h ⟨.ends m,v,args⟩ 2 = some (.typeError,u) :=
  ArrayUpdate.invoke_iff.mpr ⟨_,blocked prepared jobs first last,Nat.le_refl 2⟩

end JsProof.Objects.ArrayEnds.Locked
