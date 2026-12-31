import Test262SmClassNamesErrors
import Test262SmMethodLiteral

/-!
The first lookup aborts before the second computed name. Only sloppy assignment in the second callback publishes field1. Error identity and intrinsic constructors are observed separately in the shared harness heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassNames
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open SmIntrinsicError (Ready Checked next)
open SmMethodLiteral (Slice Command expectation GeneratedCheck)
open SmStrictRebind (less)
open SmMethodLiteral.Generated (name label stem)

open Compound.Env (Context Record Resolves read missing)
namespace Scope

def global : List String :=
  ["syntaxError","a","b","f1","f2","expr","i","unique_sym","registered_sym",
    "code","obj","g","it","next","log","assertThrowsValue"] ++ Realm.names
def env (strict : Bool) (name : String) : Context Unit where
  name := ascii name
  strict := strict
  unscopables := 0
  calls := deny
  load _ i := if (if i = 0 then ["a","arguments"] else global).contains name then some .undef else none
  store _ _ _ := none
  referenceError h := (.object h.nodes.length,(h.allocate {prototype:=none}).2)

def chain := [Record.frame 0,.frame 1,.object 4 false]
def cell : Object := {prototype:=some 0}
def empty := (FunctionNew.start.allocate cell).2
def published := empty.setNode 4 (cell.put (key "field1") (.fresh (num 1)))

def absent (strict : Bool) (h : Store) (s : String) :=
  Resolves (env strict s) h chain (.normal none,h)
def readFault (strict : Bool) (h : Store) (s : String) :=
  absent strict h s ∧ read (env strict s) h none =
    some (.throwValue (.object h.nodes.length),(h.allocate {prototype:=none}).2)

-- No Reference Record exists for the second callback's assignment.
-- Strict PutValue rejects before the object initializer. A sloppy
-- PutValue instead performs Set on the global object.
def write (strict : Bool) : Option (Outcome Unit Bool) :=
  if strict then missing (env strict "field1") empty
  else Objects.set deny empty 4 (key "field1") (num 1) (.object 4) empty.nodes.length

def Second : Bool → Prop
  | true => write true =
      some (.throwValue (.object empty.nodes.length),(empty.allocate {prototype:=none}).2)
  | false => write false = some (.normal true,published) ∧
      Set deny empty 4 (key "field1") (num 1) (.object 4) empty.nodes.length (.normal true,published) ∧
      Resolves (env false "field1") published chain (.normal (some (.object 4 false)),published) ∧
      read (env false "field1") published (some (.object 4 false)) =
        some (.normal (.object 4 false,num 1),published) ∧
      readFault false published "field2"

theorem checked (strict : Bool) :
    readFault strict empty "field1" ∧ absent strict empty "field1" ∧ Second strict := by
  have miss : absent strict empty "field1" :=
    .next rfl (.next rfl (.next rfl .absent))
  refine ⟨⟨miss,rfl⟩,miss,?_⟩
  cases strict with
  | true => rfl
  | false =>
    exact ⟨rfl,set_iff.mpr rfl,.next rfl (.next rfl (.found rfl)),rfl,
      ⟨.next rfl (.next rfl (.next rfl .absent)),rfl⟩⟩

end Scope

end JsProof.Test262.SmClassNames
