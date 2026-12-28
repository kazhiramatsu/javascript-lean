import Test262AnnexCatchLocal
import Test262ForOfArrayNext
import ObjectForInExact

/-!
The object and array are fresh and unreachable by the body. Enumeration is stable and yields exactly one key. Array iteration reads its element, runs the body with the updated binding, then observes done. A normal iteration never invokes IteratorClose.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexCatch
open GeneratorMeta (key str unpack repack)
open TryCatch (V World write fetch enter)
open Objects.ForIn (Walk run still start sound)
open ForOf.Sparse (step realm Pull)

def properties : Objects.Heap Unit :=
  ⟨[{prototype := some 1,properties :=
      [(key "propertyName",.fresh (.primitive .null))]},{}],()⟩

def enumerate : Option V := do
  let ([k],_) ← run still 8 properties (start 0) | none
  pure (stringValue k)

theorem enumerated :
    Walk still properties (start 0) [GeneratorMeta.ascii "propertyName"] properties :=
  sound (fuel := 8) rfl

theorem unique_key : enumerate = some (str "propertyName") := rfl

def array (v : V) := Objects.Arrays.build (some 1) 1 [some v]

theorem pulled (v) :
    Pull .direct (array v) 0 (.value v,realm (array v)) ∧
    Pull .direct (array v) 1 (.done,realm (array v)) :=
  ⟨.element (n := 1) (w := true) rfl (by decide) rfl
      (ForOf.Sparse.data rfl), .endOf (n := 1) (w := true) rfl (Nat.le_refl _)⟩

def save (strict : Bool) (name : String) (h : World) : Option World := do
  let v ← fetch strict "err" h
  write strict name v h

def iteration (strict : Bool) (v : V) (h : World) : Option World := do
  let t ← write strict "err" v h
  save strict "during" t

theorem current (strict old v h) : iteration strict v (enter h [("err",old)]) =
    write strict "during" v (updated h "err" old v []) := by
  unfold iteration
  rw [write_local]
  have hit : fetch strict "err" (updated h "err" old v []) = some v :=
    repack (TryCatch.local_read strict "err" v [("err",old)] h) rfl
  simp only [Bind.bind,Option.bind]
  unfold save
  rw [hit]
  rfl

def visitArray (strict : Bool) (v : V) (h : World) : Option World := do
  let (.value first,_) ← step .direct (array v) 0 | none
  let t ← iteration strict first h
  let (.done,_) ← step .direct (array v) 1 | none
  pure t

theorem exactly_once (strict v h) : visitArray strict v h = iteration strict v h := by
  rw [visitArray,(pulled v).1.computes]
  cases hit : iteration strict v h with
  | none => simp only [Bind.bind,Option.bind,hit]
  | some t => simp only [Bind.bind,Option.bind,hit,(pulled v).2.computes];rfl

end JsProof.Test262.AnnexCatch
