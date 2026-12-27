import Test262MethodLength
import ObjectLineage

/-! The method alias is resolved before EvaluateNew. Missing
[[Construct]] produces the realm's TypeError. The catch either checks
that prototype explicitly or rethrows only a local harness error.
These two tests are distinct in the fresh Script realm. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.MethodFacts
open Objects
open Constructors (Path Attempt Binds EvaluateNew)
open Properties (Table Method)
open Values (Number)

def attempt (path : Path) (alias : String) : Attempt :=
  ⟨some ⟨true,alias,.alias path⟩,.function,⟨alias,[]⟩,[],none⟩

theorem cannot_construct {table : Table} {entry : Method} {path : Path}
    (bind : Binds table path.names entry) (alias : String) (now : Number) (start : Nat) :
    EvaluateNew table now (attempt path alias) start .typeError start := by
  have linked : Constructors.Resolves now (attempt path alias).setup
      (attempt path alias).target path.names :=
    .alias (b:=⟨true,alias,.alias path⟩) .alias
  exact .rejects linked bind .done (Constructors.method_not_constructor entry)

-- The only exposed links are Object.prototype, Error.prototype,
-- TypeError.prototype, the local Test262Error.prototype, their final
-- two constructors and the freshly thrown native error.
def parent (id : ObjectId) : Object := {prototype := some id}

def ctor (id : ObjectId) (w : Bool) : Object :=
  {properties := [(prototypeKey,.data (.object id) w false false)]}

def errors : Heap Unit :=
  ⟨[{},parent 0,parent 1,parent 0,ctor 2 false,ctor 3 true,parent 2],()⟩

def Instance (constructorObject prototypeObject : ObjectId) (answer : Bool) :=
  (∀ call : Calls Unit, Get call errors constructorObject prototypeKey
    (.object constructorObject) 1 (.normal (.object prototypeObject),errors)) ∧
  Lineage.contains errors 6 prototypeObject = some answer

theorem native_instance : Instance 4 2 true :=
  ⟨fun _ => ⟨_,.own (o:=ctor 2 false) (d:=.data (.object 2) false false false) rfl rfl,
    .data⟩,rfl⟩

theorem separate_instance : Instance 5 3 false :=
  ⟨fun _ => ⟨_,.own (o:=ctor 3 true) (d:=.data (.object 3) true false false) rfl rfl,
    .data⟩,rfl⟩

inductive Handler where
  | native (expected : Bool)
  | rethrowHarness
  deriving Repr, Lean.ToExpr

def Handler.check : Handler → Bool
  | .native yes => yes
  | .rethrowHarness => true

def Handler.Passed : Handler → Prop
  | .native answer => Instance 4 2 answer
  | .rethrowHarness => Instance 5 3 false

theorem caught (ok : Handler.check mode = true) : mode.Passed := by
  cases mode with
  | native b =>
    change b = true at ok
    cases ok
    exact native_instance
  | rethrowHarness => exact separate_instance

end JsProof.Test262.MethodFacts
