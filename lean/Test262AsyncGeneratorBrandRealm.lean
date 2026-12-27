import Test262AsyncGeneratorBrandSyntax
import ObjectLineage

/-!
Ordinary lookup in the projection used by this fragment. In realm, ids 0, 1, 2 and 8 represent g, its function prototype, the shared async-generator prototype and g.prototype. Ids 3 through 5 inherit call from Function.prototype (6). A separate projection describes the prototype chain of any one fresh TypeError. Distinct thrown values keep their individual ids in the promise store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorBrand
open Objects (Value Heap Object Key)

def name (s : String) : Key := .string ((bytes s).map Char.toNat)

def functionObject : Object := {prototype := some 6}

def realm : Heap Unit :=
  ⟨[{prototype := some 1,properties := [(name "prototype",.data (.object 8) true false false)]},
    {prototype := some 6,properties := [(name "prototype",.data (.object 2) false false true)]},
    {prototype := some 9,properties := [(name "next",.data (.object 3) true false true),
      (name "return",.data (.object 4) true false true),(name "throw",.data (.object 5) true false true)]},
    functionObject,functionObject,functionObject,
    {prototype := some 7,properties := [(name "call",.data (.object 10) true false true)]},
    {},{prototype := some 2},{prototype := some 7},functionObject],()⟩

def noCall : Objects.Calls Unit := fun _ _ _ h => (.typeError,h)

def member (id : Nat) (key : String) : Option Nat := do
  let (.normal (.object v),_) ← Objects.get noCall realm id (name key) (.object id) 2 | none
  return v

def shared : Option Nat := do
  let (.normal (.object proto),_) ← Objects.Lineage.direct realm 0 | none
  member proto "prototype"

def Method.property : Method → String
  | .next => "next"
  | .close => "return"
  | .raise => "throw"

def Method.functionId : Method → Nat
  | .next => 3
  | .close => 4
  | .raise => 5

def Method.dispatch (fn : Method) : Option (Nat × Nat) := do
  let method ← member (← shared) fn.property
  return (method,← member method "call")

theorem shared_prototype : shared = some 2 ∧ member 0 "prototype" = some 8 ∧
    Objects.Lineage.contains realm 8 2 = some true := ⟨rfl,rfl,rfl⟩

theorem dispatched (fn : Method) : fn.dispatch = some (fn.functionId,10) := by
  cases fn <;> rfl

def errors : Heap Unit :=
  ⟨[{prototype := some 1},{prototype := some 2},{prototype := some 3},{},
     {prototype := some 2}],()⟩

def Target.expectedPrototype : Target → Nat
  | .type => 1
  | .error => 2
  | .range => 4

def Target.matches (ctor : Target) : Option Bool :=
  Objects.Lineage.contains errors 0 ctor.expectedPrototype

def Target.accepts : Target → Bool
  | .range => false
  | _ => true

theorem instance_test (ctor : Target) : ctor.matches = some ctor.accepts := by
  cases ctor <;> rfl

theorem expected (ctor : Target) : ctor.accepts = true ↔ ctor = .type ∨ ctor = .error := by
  cases ctor with
  | type => exact ⟨fun _ => .inl rfl,fun _ => rfl⟩
  | error => exact ⟨fun _ => .inr rfl,fun _ => rfl⟩
  | range =>
    constructor
    · intro bad; cases bad
    · rintro (bad | bad) <;> cases bad

end JsProof.Test262.AsyncGeneratorBrand
