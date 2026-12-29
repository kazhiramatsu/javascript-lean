import Test262EvalInheritedStrict

/-!
The same inherited caller mode enables a pair of early errors and a later reference failure, or three permitted increments. All three strict errors are fresh objects from one realm. The sloppy count proof uses the direct Site on each call and carries the entire updated global state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalInherited
open Values (Text)
open GeneratorMeta (V key ascii num unpack repack poisonCall hidden fn link)
open Objects (Object Descriptor)
open FunctionNew.Read (Reader)
open AsyncFromSync (take textToken numberToken)
open EvalResult (Site Engine)
open EvalStrictness (Increment Before unresolvable inherited throwMissing reference)

def firstError := fault initial
def secondError := fault firstError.2
def lastError := reference secondError.2
def directStrict : Site := ⟨true,true⟩
def directSloppy : Site := ⟨false,true⟩

structure Denied (x y z : Text) : Prop where
  first : diagnose x = some .reserved
  second : diagnose y = some .objectEnv
  last : EvalStrictness.readBody z = some ⟨false,.assign⟩
  before : Evidence x .reserved
  during : Evidence y .objectEnv
  assignment : EvalStrictness.Recovered z ⟨false,.assign⟩
  rule1 : failEarly directStrict x initial = some firstError
  observed1 : inherited firstError.1 firstError.2 = some (.object syntaxCtor)
  rule2 : failEarly directStrict y firstError.2 = some secondError
  observed2 : inherited secondError.1 secondError.2 = some (.object syntaxCtor)
  rule3 : EvalStrictness.invoke directStrict z secondError.2 = some (throwMissing secondError.2)
  observed3 : inherited lastError.1 lastError.2 = some (.object EvalStrictness.ctor)
  different : firstError.1 ≠ secondError.1 ∧ secondError.1 ≠ lastError.1 ∧ firstError.1 ≠ lastError.1
  preserved : lastError.2.globals = initial.globals

theorem denied {x y z}
    (a : diagnose x = some .reserved) (b : diagnose y = some .objectEnv)
    (c : EvalStrictness.readBody z = some ⟨false,.assign⟩) : Denied x y z := by
  refine ⟨a,b,c,evidence a,evidence b,EvalStrictness.recovered c,
    failEarly_iff.mpr ⟨rfl,⟨_,a⟩,rfl⟩,inherited_syntax (s:=initial) rfl,
    failEarly_iff.mpr ⟨rfl,⟨_,b⟩,rfl⟩,inherited_syntax (s:=firstError.2) rfl,?_,
    EvalStrictness.inherited_reference (s:=secondError.2) rfl,?_,rfl⟩
  · apply EvalStrictness.invoke_iff.mpr
    exact ⟨_,.thrown lastError.1,c,EvalStrictness.recovered c,rfl,rfl⟩
  · change Objects.Value.object 15 ≠ .object 16 ∧ Objects.Value.object 16 ≠ .object 17 ∧
      Objects.Value.object 15 ≠ .object 17
    decide

def Counts (x y z : Increment) := ∃ a b c,
    EvalStrictness.invoke directSloppy x.text (EvalStrictness.countWorld 0) = some (.normal (num 1),a) ∧
    x.observed a = some true ∧
    EvalStrictness.invoke directSloppy y.text a = some (.normal (num 2),b) ∧
    y.observed b = some true ∧
    EvalStrictness.invoke directSloppy z.text b = some (.normal (num 3),c) ∧
    z.observed c = some true ∧ EvalStrictness.countAt c 3 ∧
    c.globals.own (key "static") = some (.fresh .undef) ∧
    c.globals.own (key "unresolvable") = some (.fresh (.primitive .null))

theorem countEffects {x y z : Increment} (a : x.hits .reserved 1) (b : y.hits .objectEnv 2)
    (c : z.hits .missing 3) : Counts x y z := by
  obtain ⟨_,_,_,r1,r2,r3,tx,ty,tz,st,missing⟩ := EvalStrictness.advanceCount
  exact ⟨_,_,_,
    EvalStrictness.invoke_iff.mpr ⟨_,_,a.1,EvalStrictness.recovered a.1,r1,rfl⟩,
    EvalStrictness.sawCounter a tx,
    EvalStrictness.invoke_iff.mpr ⟨_,_,b.1,EvalStrictness.recovered b.1,r2,rfl⟩,
    EvalStrictness.sawCounter b ty,
    EvalStrictness.invoke_iff.mpr ⟨_,_,c.1,EvalStrictness.recovered c.1,r3,rfl⟩,
    EvalStrictness.sawCounter c tz,tz,st,missing⟩

theorem modeChoice (caller : Bool) :
    (Site.mk caller true).strict false = caller ∧
      (Site.mk caller false).strict false = false := by
  cases caller <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.EvalInherited
