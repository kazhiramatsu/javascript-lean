import JPreservationGlobalOwn
import JSiteDataChecked
import JSourceGetOnlyAccess

/-!
All derivations with a fixed ordinary receiver and a present own data
property. Use the shared inversion of the corrected rules, not the
existence of one well-formed derivation as a determinism argument.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRead
open Concrete Total Total.Heap Values Window JsProof.JSCert.Source
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s : State} {l : E .t_object_loc} {name : Text} {c m : T}
  {o : Objects.Object} {v : Objects.Value} {w e a : Bool} {cfg : Input}
  {ctx : Typed.Context} {out : E .t_out}

theorem Ordinary.known (hs : StateOK s.val)
    (ready : HeapReplay.Ready s l o c m) (ordinary : Ordinary (record o c m))
    (found : o.own (.string name) = some (.data v w e a)) :
    UniqueGet.Known s l.val name (some (.data v w e a)) := by
  have obj : Script.Global.DescriptorAt s.val l.val name (some (.data v w e a)) :=
    ⟨ready.pointer,⟨o,by rw [ready.found]; rfl,found⟩,by rw [ready.found]; exact ordinary.own⟩
  refine ⟨hs.clean,ready.pointer,?_,?_,fun h => (nomatch h),?_⟩
  · rw [ready.found]; exact ordinary.get
  · rw [ready.found]; exact ordinary.property
  · exact fun run code => Script.Global.own_known hs obj run code

theorem ordinary_iff (hs : StateOK s.val)
    (ready : HeapReplay.Ready s l o c m) (ordinary : Ordinary (record o c m))
    (valid : Text.Valid name) (found : o.own (.string name) = some (.data v w e a)) :
    Execution.Derives cfg (.expr s ctx (F.spec_object_get_2 l (HeapReplay.key valid)) out) ↔
      out.val = normalOut s.val (.val v) := by
  constructor
  · intro run
    apply UniqueGet.request (ordinary.known hs ready found) .data run
    exact node_eq (xs:=[l.val,units name]) r828 (by simp [ready.pointer,units,T.ok])
  · intro eq
    have same : out = DataGet.result s v w e a := Subtype.ext
      (eq.trans (DataGet.normal hs.clean v w e a).symm)
    exact same.symm ▸ (current ready ordinary valid found cfg ctx).execution

theorem ordinary_preserved (table : NoSymbols.Tables cfg)
    (hs : StateOK s.val) (all : ES5Tables s.val) (hc : Context s.val ctx.val)
    (ready : HeapReplay.Ready s l o c m) (ordinary : Ordinary (record o c m))
    {i : Nat} (ptr : l.val = loc i) (good : Text.Representable name)
    (found : o.own (.string name) = some (.data v w e a))
    (run : Execution.Derives cfg (.expr s ctx (F.spec_object_get_2 l (HeapReplay.key good.1)) out)) :
    let g := Judgment.expr s ctx (F.spec_object_get_2 l (HeapReplay.key good.1)) out
    InputOK g ∧ Inspection.Certified cfg g ∧ OutputOK g ∧
      out.val = normalOut s.val (.val v) ∧ Value s.val (.val v) ∧ ES5Tables (out.val.atN 0) := by
  intro g
  have input := ordinary_input hs hc ready ptr good out
  have output := (ordinary_iff hs ready ordinary good.1 found).mp run
  have value : Value s.val (.val v) := (all l.val (bound_record ready.found)).read ready.found found
  have same : out = DataGet.result s v w e a := Subtype.ext
    (output.trans (DataGet.normal hs.clean v w e a).symm)
  refine ⟨input,(NoSymbols.execution_iff table (NoSymbols.ofInput input)).mp run,?_,output,value,?_⟩
  · unfold g
    rw [same]
    exact (ordinary_output hs ctx l _ v w e a).mpr value
  · rw [output]
    exact all

end JsProof.JSCert.Typed.Invariant.PropertyRead
