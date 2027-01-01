import FlowTypedArrayConcreteType
import FlowTypedArrayConcreteReflect
import FlowTypedArrayConcreteCompare

/-! The same input can require no helper, the property helper, or the
constructor helper. Preserve that distinction across both source cuts. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayConcreteComposition
open Objects (Calls Heap ObjectId Descriptor)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Field address projection holderNode holder_node)
open TypedArrayBrands (Node Store)
open TypedArrayInstances (Getter initial created)
open TypedArrayChecks (Target)
open TypedArrayConcrete (Throwing proto)
open Flow (Runs)
variable {site : Target} {expected : BuiltinProbe.Expectation} {field : Field}
  {kind other : Element} {fb : Calls Unit}
open TypedArrayConcrete (parse requires check Verified)
variable {program : TypedArrayConcrete.Program}

def Ran : TypedArrayConcrete.Program → Prop
  | .typeOf kind name next => TypeTest kind name next
  | .throws p => Raised p
  | .construct kind result => Reflected kind result
  | .fields t e => ∃ f, Examined t e f
  | .prototype k other e => ∃ f, Compared k other e f

theorem ran_iff : Ran program ↔ Verified program := by
  constructor
  · intro ran
    cases program with
    | typeOf =>
      obtain ⟨fn,name,rest⟩ := type_iff.mp ran
      exact .typeOf fn name rest
    | throws => exact .throws (raised_iff.mp ran)
    | construct =>
      obtain ⟨reflects,same,check,new⟩ := reflected_iff.mp ran
      exact .construct reflects same check new
    | fields =>
      obtain ⟨_,exam⟩ := ran
      exact .fields (examined_iff.mp exam)
    | prototype =>
      obtain ⟨_,compare⟩ := ran
      obtain ⟨read,new,same,exam⟩ := compared_iff.mp compare
      exact .prototype read new same exam
  · intro verified
    cases verified with
    | typeOf fn name rest => exact type_iff.mpr ⟨fn,name,rest⟩
    | throws raised => exact raised_iff.mpr raised
    | construct reflect same check new => exact reflected_iff.mpr ⟨reflect,same,check,new⟩
    | fields exam => exact ⟨_,examined_iff.mpr exam⟩
    | prototype read new same exam => exact ⟨_,compared_iff.mpr ⟨read,new,same,exam⟩⟩

def PassWith (helper : Option String) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts body, LexedWith (AccessorScan.lexCut a b) strict effective ts ∧
    parse ts = some body ∧ requires body = helper ∧ Ran body

def Pass (strict : Bool) (effective : String) : Prop := ∃ helper, PassWith helper strict effective

theorem pass_with_iff {helper : Option String} {strict : Bool} {effective : String} :
    PassWith helper strict effective ↔ TypedArrayConcrete.PassWith helper strict effective :=
  ⟨fun ⟨a,b,ts,p,lex,read,link,done⟩ => ⟨a,b,ts,p,lex,read,link,ran_iff.mp done⟩,
    fun ⟨a,b,ts,p,lex,read,link,done⟩ => ⟨a,b,ts,p,lex,read,link,ran_iff.mpr done⟩⟩

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedArrayConcrete.Pass strict effective :=
  exists_congr fun _ => pass_with_iff

theorem pass_with_cut {src header body a b : String} {ts : Lex.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AccessorScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    {helper : Option String} (linked : requires program = helper)
    (ok : check program = true) (strict : Bool) : PassWith helper strict (script strict src) :=
  pass_with_iff.mpr (TypedArrayConcrete.pass_with_cut bind comment tokens parsed linked ok strict)

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AccessorScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedArrayConcrete.pass_cut bind comment tokens parsed ok strict)

end JsProof.Test262.TypedArrayConcreteComposition
