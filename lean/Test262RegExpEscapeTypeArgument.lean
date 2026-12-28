import Test262RegExpEscape
import Test262RegExpInvalidRealm
import Test262StringCreationRealm
import Test262IntrinsicTypeRules
import ObjectArrayCreate

/-! ECMA-262 (2025) §§13.2, 13.5.3, 22.1.1 and 22.2.5.1.
Evaluate the argument before testing its ECMAScript type. Object and
array literals allocate fresh identities. A new String value contains
the string data slot and still takes the non-string path. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpEscapeType
open Objects
open Values (Text Datum)
open StringScripts (World proto)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolved)
open RegExpInvalid (constructor origin)

def initial : World :=
  let s := (constructor 1 11).put (key "fromCharCode") (BoxedBrand.link 6)
  let h := (RegExpEscape.initial.setNode 4 s).setNode 7 (constructor 1 9)
  {nodes := h.nodes ++ [proto 0,origin 8 7,Arrays.build (some 0) 0 [],origin 0 4],
   extra := StringCreation.remember h.extra 11 (.primitive (.text []))}

def stringRef : Lookup := ⟨2,key "String",.object 4⟩
def create := {StringCreation.realm with ctor := 4}
def callable (i : ObjectId) := [1,3,4,5,6,7].contains i

theorem installed :
    Resolved initial RegExpEscape.escapeRefs ∧ RegExpEscape.errorRef.Read initial ∧
    stringRef.Read initial ∧
    IntrinsicType.typeOf callable (.object 5) = GeneratorMeta.str "function" :=
  ⟨resolved rfl,Lookup.read rfl,Lookup.read rfl,rfl⟩

inductive Argument where
  | scalar (d : Datum)
  | object
  | array
  | wrapper (s : Text)
  deriving Lean.ToExpr, Repr

def argument (h : World) : Argument → Option (Objects.Value × World)
  | .scalar d => some (.primitive d,h)
  | .object =>
    let (i,t) := h.allocate (proto 0)
    some (.object i,t)
  | .array => do
    let a ← Arrays.literal (some 10) []
    let (i,t) := h.allocate a
    return (.object i,t)
  | .wrapper s => do
    guard (stringRef.check h)
    let (.normal v,t) ← Strings.Creation.run create h true
      (.supplied (.primitive (.text s)) none) | none
    return (v,t)

def Fresh (h : World) (o : Object) (v : Objects.Value) (t : World) :=
  ∃ i, h.allocate o = (i,t) ∧ h.node i = none ∧ t.node i = some o ∧ v = .object i

inductive Prepared (h : World) : Argument → Objects.Value → World → Prop where
  | scalar : Prepared h (.scalar d) (.primitive d) h
  | object : Fresh h (proto 0) v t → Prepared h .object v t
  | array : Arrays.literal (some 10) [] = some a → Fresh h a v t → Prepared h .array v t
  | wrapper : stringRef.Read h →
      Strings.Creation.Executed create h true (.supplied (.primitive (.text s)) none) (.normal v,t) →
      Prepared h (.wrapper s) v t

theorem allocated (h : World) (o : Object) :
    Fresh h o (.object (h.allocate o).1) (h.allocate o).2 :=
  ⟨_,rfl,h.allocate_fresh o,h.node_allocate o,rfl⟩

theorem prepared (ok : argument h a = some (v,t)) : Prepared h a v t := by
  cases a with
  | scalar => cases ok;exact .scalar
  | object => cases ok;exact .object (allocated _ _)
  | array => cases ok;exact .array rfl (allocated _ _)
  | wrapper s =>
    rw [argument] at ok
    cases found : stringRef.check h with
    | false => rw [found] at ok;cases ok
    | true =>
      rw [found] at ok
      change (Strings.Creation.run create h true (.supplied (.primitive (.text s)) none)).bind _ =
        some (v,t) at ok
      obtain ⟨⟨result,u⟩,made,done⟩ := Assign.bind_some_iff.mp ok
      cases result with
      | normal y => cases done;exact .wrapper (Lookup.read found) (Strings.Creation.executed made)
      | _ => cases done

end JsProof.Test262.RegExpEscapeType
