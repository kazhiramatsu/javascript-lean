import ObjectStringCreationBox
import Test262StringCalls
import Test262StringFactoryStart
import Test262SymbolData
import Test262RoundMV
import ObjectLineage

/-! String and its global binding, prototype and immutable length.
The projected built-ins retain the identities of StringCalls. Only
the methods reached by this language of scripts are callable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringCreation
open Objects
open Objects.Strings
open StringScripts (World State getter proto lookup)
open PrimitiveHome (key)
open BoxedBrand (link)
open Values (Text Number)

def remember (s : State) (i : ObjectId) (v : Objects.Value) : State :=
  {s with wrappers := (i,v) :: s.wrappers}

def prototype : Object :=
  let methods := StringCalls.methods.map fun m => (m.key, link m.id)
  StringScripts.boxPrototype 13
    ([(key "constructor",link 35),
      (Assign.lengthKey,.data (.primitive (.number .posZero)) false false false)] ++ methods)

def constructorObject := proto 34
  [(key "prototype",.data (.object 13) false false false),
   (Assign.lengthKey,.data (.primitive (.number (Number.ofNat 1))) false false true),
   (key "name",.data (.primitive (.text (Assignments.ascii "String"))) false false true)]

def initial : World :=
  let h := StringCalls.initial.setNode 13 prototype
  {nodes := h.nodes ++ [proto 0,constructorObject,proto 0 [(key "String",link 35)]],
   extra := remember h.extra 13 (.primitive (.text []))}

def realm : Creation.Realm State :=
  ⟨StringCalls.ops,getter,StringFactory.keys,35,remember⟩

def boxes : Boxing.Realm State := ⟨0,StringScripts.wrapperPrototype,remember⟩

theorem linkage :
    Get getter initial 36 (key "String") (.object 36) 3 (.normal (.object 35),initial) ∧
    Get getter initial 35 (key "prototype") (.object 35) 3 (.normal (.object 13),initial) ∧
    Get getter initial 13 (key "constructor") (.object 13) 3 (.normal (.object 35),initial) :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

theorem empty_prototype :
    StringScripts.unbox initial 14 13 = some (.primitive (.text [])) ∧
    prototype.own Assign.lengthKey =
      some (.data (.primitive (.number .posZero)) false false false) := ⟨rfl,rfl⟩

theorem constructor_length : constructorObject.own Assign.lengthKey =
    some (.data (.primitive (.number (Number.ofNat 1))) false false true) := rfl

theorem descriptions (d : Option Text) : Creation.descriptive d =
    SymbolPrototype.descriptive d := rfl

theorem remembers (s : State) (i : ObjectId) (v : Objects.Value) :
    ((remember s i v).wrappers.find? (fun p => p.1 == i)) = some (i,v) := by
  have ok : (i == i) = true := Nat.beq_refl i
  simp only [remember,List.find?_cons,ok]

theorem boxed_slot (ok : Creation.Boxed realm h s i u) :
    StringScripts.unbox u 14 i = some (.primitive (.text s)) := by
  obtain ⟨_,t,_,_,_,_,_,_,saved,_⟩ := ok
  change u.extra = remember t.extra i (.primitive (.text s)) at saved
  rw [StringScripts.unbox,saved,remembers]
  rfl

end JsProof.Test262.StringCreation
