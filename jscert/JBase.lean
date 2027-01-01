import ObjectRules
namespace JsProof.JSCert
structure Model where
  D : Type
  sort : String → D → Prop
  op : String → List D → D
  holds : D → Prop

abbrev B (m : Model) (s : String) := {v : m.D // m.sort s v}
inductive Goal (D : Type) where
  | javascript (program out : D)
  | prog (state ctx code out : D)
  | stat (state ctx code out : D)
  | expr (state ctx code out : D)
  | spec (state ctx code answer : D)

noncomputable def choose {α : Type} (p : Prop) (a b : α) : α :=
  @ite α p (Classical.propDecidable p) a b
end JsProof.JSCert
