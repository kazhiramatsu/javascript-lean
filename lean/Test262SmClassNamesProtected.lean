import Test262SmClassNamesScope

/-!
Install non-configurable throwing accessors. Assigning to a fresh receiver would invoke the inherited setter. Defining an own literal property or replacing it operates directly on the receiver and suppresses both inherited hooks.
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

namespace Protected
open Objects.Properties (applyOne Applies Fields)

def before := (FunctionNew.ordinary (FunctionNew.ordinary FunctionNew.start "set" 1).2 "get" 1).2
def fields : Fields := {getter:=some (some 7),setter:=some (some 5)}
def parent := FunctionNew.root.put (key "x") fields.complete
def installed := before.setNode 0 parent
def empty := (installed.allocate SmMethodYield.holder).2
def target := 8

def trap : Calls Unit := fun id self args h =>
  if self = .object target ∧ ((id = 5 ∧ args.length = 1) ∨ (id = 7 ∧ args = []))
  then (.throwValue (str "FAIL"),h) else (.typeError,h)

structure Poisoned : Prop where
  setter : before.node 5 = some (FunctionNew.ordinaryFunction "set" 1 4)
  getter : before.node 7 = some (FunctionNew.ordinaryFunction "get" 1 6)
  created : Applies .object before 0 (key "x") fields (.normal (.object 0),installed)
  access : parent.own (key "x") = some (.accessor (some 7) (some 5) false false)
  read : Get trap empty target (key "x") (.object target) 3 (.throwValue (str "FAIL"),empty)
  write : ∀ v, Set trap empty target (key "x") v (.object target) 3
    (.throwValue (str "FAIL"),empty)

theorem poisoned : Poisoned :=
  ⟨rfl,rfl,Objects.Properties.applyOne_iff.mp rfl,rfl,get_iff.mpr rfl,
    fun _ => set_iff.mpr rfl⟩

def object (v : V) := SmMethodYield.holder.put (key "x") (.fresh v)
def box (v : V) := empty.setNode target (object v)

theorem own (v : V) :
    SmMethodYield.Written empty target (key "x") v (box v) ∧
    Get trap (box v) target (key "x") (.object target) 3 (.normal v,box v) ∧
    (box v).node 0 = some parent :=
  ⟨Objects.Properties.applyOne_iff.mp rfl,get_iff.mpr rfl,rfl⟩

def redefined (x y : V) := (box x).setNode target ((object x).put (key "x") (.fresh y))

theorem twice :
    SmMethodYield.Written (box (num 1)) target (key "x") (num 2)
      (redefined (num 1) (num 2)) ∧
    Get trap (redefined (num 1) (num 2)) target (key "x") (.object target) 3
      (.normal (num 2),redefined (num 1) (num 2)) ∧
    (redefined (num 1) (num 2)).node 0 = some parent :=
  ⟨Objects.Properties.applyOne_iff.mp rfl,get_iff.mpr rfl,rfl⟩

end Protected

end JsProof.Test262.SmClassNames
