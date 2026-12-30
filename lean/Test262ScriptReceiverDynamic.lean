import Test262ScriptReceiverLayout

/-!
CreateDynamicFunction targets global code. The generated bodies carry no strict directive. Outer strictness applies to Script bindings but cannot force these two ordinary functions into strict mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ScriptReceiver
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

open FunctionNew (ordinary ordinaryFunction ordinaryPrototype deny)
open TopLevel (Env)
open TopLevel (varProperty)
open GeneratorMeta (hidden fn unpack repack)
open SimpleFormal (Created created)


def dynamicKey := key "MyFunction"
def objectKey := key "MyObject"
def myFn := host.put dynamicKey (varProperty .undef)
def both := myFn.put objectKey (varProperty .undef)
def fnDeclared := initial.setNode 4 myFn
def pairDeclared := initial.setNode 4 both
def compiled (h : Store) := (FunctionNew.ordinary h "anonymous" 0).2
def expose (o : Object) (id : Nat) := o.put dynamicKey (varProperty (.object id))
def publish (o : Object) (id : Nat) := o.put objectKey (varProperty (.object id))

def dynamicAllocation (strict : Bool) (h : Store) (o : Object) (old : V) (id : Nat) (t : Store) :=
  h.node 4 = some o ∧ Get deny h 4 fnKey global 1 (.normal (.object 3),h) ∧
  Created ⟨none,[]⟩ "anonymous" h (GlobalVar.env o) ∧
  (FunctionNew.ordinary h "anonymous" 0).1 = id ∧
  GlobalVar.Assigned 4 deny strict (compiled h) dynamicKey old (.object id) t

def fnFirst := (compiled fnDeclared).setNode 4 (expose myFn 8)
def fnNext := (compiled fnFirst).setNode 4 (expose (expose myFn 8) 10)

structure CompiledCalls (outer : Bool) : Prop where
  declaration : GlobalVar.Introduced 4 outer initial dynamicKey fnDeclared
  first : dynamicAllocation outer fnDeclared myFn .undef 8 fnFirst
  result : CallGlobal fnFirst 8 false
  second : dynamicAllocation outer fnFirst (expose myFn 8) (.object 8) 10 fnNext
  result2 : CallGlobal fnNext 10 true

theorem compiled_calls (outer : Bool) : CompiledCalls outer :=
  ⟨GlobalVar.introduced rfl _,
    ⟨rfl,get_iff.mpr rfl,created ..,rfl,GlobalVar.assigned _ rfl _⟩,
    call_global (get_iff.mpr rfl) _ _,
    ⟨rfl,get_iff.mpr rfl,created ..,rfl,GlobalVar.assigned _ rfl _⟩,
    call_global (get_iff.mpr rfl) _ _⟩

def fnA := (compiled pairDeclared).setNode 4 (expose both 8)
def instanceA := withSelf fnA 7 9
def mid := publish (expose both 8) 9
def afterA := instanceA.setNode 4 mid
def fnB := (compiled afterA).setNode 4 (expose mid 11)
def instanceB := withSelf fnB 10 12
def afterB := instanceB.setNode 4 (publish (expose mid 11) 12)

structure CompiledNew (outer : Bool) : Prop where
  declaration : GlobalVar.Introduced 4 outer initial dynamicKey fnDeclared
  declaration2 : GlobalVar.Introduced 4 outer fnDeclared objectKey pairDeclared
  first : dynamicAllocation outer pairDeclared both .undef 8 fnA
  build : Constructed false false fnA 8 7 9
  posted : GlobalVar.Placed 4 deny outer instanceA objectKey (.object 9) afterA
  result : Seen afterA 9
  second : dynamicAllocation outer afterA mid (.object 8) 11 fnB
  build2 : Constructed false true fnB 11 10 12
  posted2 : GlobalVar.Assigned 4 deny outer instanceB objectKey (.object 9) (.object 12) afterB
  result2 : Seen afterB 12
  kept : Seen afterB 9

theorem compiled_new (outer : Bool) : CompiledNew outer :=
  ⟨GlobalVar.introduced rfl _,GlobalVar.introduced rfl _,
   ⟨rfl,get_iff.mpr rfl,created ..,rfl,GlobalVar.assigned _ rfl _⟩,
   built rfl rfl rfl (get_iff.mpr rfl) rfl,
   GlobalVar.placed _ rfl _,seen rfl rfl rfl rfl rfl,
   ⟨rfl,get_iff.mpr rfl,created ..,rfl,GlobalVar.assigned _ rfl _⟩,
   built rfl rfl rfl (get_iff.mpr rfl) rfl,
   GlobalVar.assigned _ rfl _,seen rfl rfl rfl rfl rfl,seen rfl rfl rfl rfl rfl⟩

end JsProof.Test262.ScriptReceiver
