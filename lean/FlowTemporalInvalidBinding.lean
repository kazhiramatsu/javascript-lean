import FlowTemporalBrandValue
import FlowTemporalLookup
import Test262TemporalInvalid

/-!
An optional pre-existing instance and freshly constructed comparison
operands share the same constructor semantics as receiver tests. The
binding may precede or follow creation of the literal row array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInvalidComposition
open Objects Objects.Temporal TemporalInvalid
open Values (Text)
open GeneratorMeta (V key num str)
open IntrinsicOwn (Reads HasSlot)
open TemporalWorld
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u : World S}
  {r : TemporalInvalid.Realm} {s : Site} {strict : Bool}
  {p : TemporalInvalid.Program} {v : V} {i j a : ObjectId} {x : Text}

open TemporalConstruct (Input)

def construct (r : TemporalInvalid.Realm) (input : Input) : Code S ObjectId :=
  (TemporalBrandComposition.construct r.toRealm input).bind fun
    | .object i => .done i
    | _ => .blocked "Temporal construction did not return an object"

theorem construct_iff {input : Input} :
    Runs sys (construct r input) w i t ↔ New r w input i t := by
  rw [construct,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,ran,done⟩
    obtain ⟨_,rfl,made⟩ := TemporalBrandComposition.construct_iff.mp ran
    cases done
    exact made
  · intro made
    exact ⟨_,_,TemporalBrandComposition.construct_iff.mpr ⟨_,rfl,made⟩,.done⟩

def setup (r : TemporalInvalid.Realm) : Option Fixture → Code S ObjectId
  | none => .done 0
  | some b => construct r b.input

theorem setup_iff {b : Option Fixture} :
    Runs sys (setup r b) w i t ↔ Setup r w b i t := by
  constructor
  · intro ran
    cases b with
    | none => cases ran; exact .empty
    | some => exact .bind (construct_iff.mp ran)
  · intro ok
    cases ok with
    | empty => exact .done
    | bind made => exact construct_iff.mpr made

def operand (r : TemporalInvalid.Realm) (bound : ObjectId) : Operand → Code S ObjectId
  | .bound => .done bound
  | .fresh input => construct r input

theorem operand_iff {arg : Operand} :
    Runs sys (operand r i arg) w j t ↔ Evaluate r w i arg j t := by
  constructor
  · intro ran
    cases arg with
    | bound => cases ran; exact .ref
    | fresh => exact .fresh (construct_iff.mp ran)
  · intro ok
    cases ok with
    | ref => exact .done
    | fresh made => exact construct_iff.mpr made

theorem construction_preserves {input : Input} (made : New r w input i t) : w.extendsHeap t := by
  obtain ⟨_,_,_,_,created⟩ := made
  exact created.2.2.2.2.2.2

theorem setup_preserves {b : Option Fixture} (ok : Setup r w b i t) : w.extendsHeap t := by
  cases ok with
  | empty => exact World.unchanged _
  | bind made => exact construction_preserves made

theorem operand_preserves {arg : Operand} (ok : Evaluate r w i arg j t) : w.extendsHeap t := by
  cases ok with
  | ref => exact World.unchanged _
  | fresh made => exact construction_preserves made

end JsProof.Test262.TemporalInvalidComposition
