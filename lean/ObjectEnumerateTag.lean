import ObjectEnumerateOrdinary
import ObjectTag

/-! ArrayCreate in the ordinary Object.keys and Object.getOwnPropertyNames
paths depends on the intrinsic array factory. No function supplied
through the global Array binding can participate. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Enumerate
variable {S : Type}

inductive NameList where
  | keys | names
  deriving Repr, Lean.ToExpr

def NameList.method : NameList → Method
  | .keys => .enumerable .keys
  | .names => .names

theorem NameList.independent (m : NameList) (f : Arrays.Factory S)
    (call other : Calls S) (box alt : Assign.Boxing S)
    {h : Heap S} {i : ObjectId} {o : Object} (seen : h.node i = some o) :
    run (ordinary f call box) h m.method (.object i) =
      run (ordinary f other alt) h m.method (.object i) := by
  cases m with
  | keys => rw [NameList.method,Enumerate.keys seen,Enumerate.keys seen]
  | names => rw [NameList.method,Enumerate.names seen,Enumerate.names seen]

theorem ResultArray.tagged {ops : Ops S} {out : Trace S} {i : ObjectId}
    (made : ResultArray ops out i) (tag : Tagging.Operations S)
    (array : ∀ s, tag.brands.array {out.heap with extra := ops.factory.brand i s} i = true)
    (t : Heap S)
    (read : tag.get out.heap i Tagging.tagKey (.object i) = some (.normal .undef,t)) :
    Tagging.Describes tag out.heap (.object i)
      (.normal (Tagging.surround (Tagging.ascii "Array")),t) := by
  obtain ⟨_,_,o,_,node,_⟩ := made.shape
  obtain ⟨before,_,_,created,_⟩ := made
  have ok : tag.brands.array out.heap i = true := by
    have brand := array before.extra
    rw [← created.brand] at brand
    exact brand
  exact .read (isArray := true) (i := i) (observed := (.normal .undef,t)) rfl
    (.array node ok) read

end JsProof.Objects.Enumerate
