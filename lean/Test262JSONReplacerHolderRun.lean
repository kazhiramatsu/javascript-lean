import Test262JSONReplacerHolderCall

/-! Read the holder captured in the replacer and perform the complete
verifyProperty probe. The probe can affect only the captured holder. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONReplacerHolder
open Objects
open Values (Text)
open JSONWrapper (empty setter parent)
open GeneratorMeta (ascii)

structure Program where
  tag : Text
  size : Nat
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

def check (p : Program) :=
  decide (p.tag = ascii "object" ∧ p.size = 1 ∧ p.writable = true ∧
    p.enumerable = true ∧ p.configurable = true)

def Verified (p : Program) :=
  Objects.Properties.Applied {} empty {setter := some (some 2)} parent ∧
  Objects.Properties.Applied (Reviver.fresh 0) empty (.full (.fresh input)) (Reviver.root 0 input) ∧
  JSONSetup.Run ops 3 0 initial input (.object fn) .undef (.normal none,result) ∧
  ∃ o, result.extra = some holder ∧ result.node holder = some o ∧
    p.tag = ascii "object" ∧
    (∀ r, Lineage.objectGet r result (.object holder) = some (.normal (.object 0),result)) ∧
    o.ownKeys = [empty] ∧ o.ownKeys.length = p.size ∧ o.extensible = true ∧
    o.own empty = some (.data input p.writable p.enumerable p.configurable) ∧
    ∃ trial out, Classes.Fields.trial none input = some trial ∧
      JSONProbe.Tested setter false result holder empty input trial out ∧
      out.extra = result.extra ∧ ∀ j, j ≠ holder → out.node j = result.node j

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨tag,size,w,e,c⟩ := of_decide_eq_true ok
  have node : result.node holder = some (Reviver.root 0 input) := by rfl
  have own : (Reviver.root 0 input).own empty = some (.fresh input) :=
    Object.own_put _ _ _
  refine ⟨JSONWrapper.setter_installed,data_slot,observed,_,rfl,node,tag,?_,rfl,size.symm,
    rfl,?_,?_⟩
  · intro r
    rw [Lineage.object_agrees,Lineage.reflectGet,Lineage.direct,node]
    rfl
  · rw [w,e,c]
    exact own
  · have selected : Classes.Fields.trial none input =
        some (GeneratorMeta.str "unlikelyValue") := by rfl
    obtain ⟨out,trial,same,frame⟩ := JSONProbe.tested node own rfl selected setter false
    exact ⟨_,out,selected,trial,same,frame⟩

end JsProof.Test262.JSONReplacerHolder
