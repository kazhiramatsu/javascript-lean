import Test262CallTargetInvoke

/-!
Repeated new invocations allocate distinct objects while observing the same function value. Reflect.construct first uses f and then the explicitly supplied constructor. Both invocations evaluate f's body and write the binding using the selected newTarget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallTarget
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open FunctionNew (ordinary deny)
open TopLevel (varProperty)
open AsyncActivation (Receiver bindThis)
open FunctionDispatch (Request)


def plainOne (v : V) := ((ready v).allocate (FunctionNew.Base.fresh 0 (.object 6))).2
def plainTwo (v : V) := ((plainOne v).allocate (FunctionNew.Base.fresh 0 (.object 6))).2

def Twice (strict : Bool) :=
  Declared strict ∧
  New strict 7 7 [] null (ready null) 8 (plainOne (.object 7)) ∧
  GlobalVar.Assigned global deny strict (plainOne (.object 7)) slot (.object 7) null (plainOne null) ∧
  read (plainOne null) f (.object 7) ∧
  New strict 7 7 [] null (plainOne null) 9 (plainTwo (.object 7)) ∧
  (plainTwo (.object 7)).node 8 = some (FunctionNew.Base.fresh 0 (.object 6)) ∧
  (plainTwo (.object 7)).node 9 = some (FunctionNew.Base.fresh 0 (.object 6))

theorem twice (strict : Bool) : Twice strict :=
  ⟨basic strict,constructed _ (get_iff.mpr rfl) rfl rfl,GlobalVar.assigned _ rfl _,
   get_iff.mpr rfl,constructed _ (get_iff.mpr rfl) rfl rfl,rfl,rfl⟩

def constructors (_ : Store) (i : ObjectId) := decide (i = 7 ∨ i = 9)
def construct (old : V) : BoundForward.Build Unit := fun h f args n => do
  let (c,t) ← FunctionNew.Base.construct deny (body f n args old) 0 n h.nodes.length h
  match c with
  | .normal (.object i) => pure (.normal i,t)
  | .throwValue e => pure (.throwValue e,t)
  | .typeError => pure (.typeError,t)
  | _ => none

def Reflected (strict : Bool) (old : V) (source : Option V) (n a : ObjectId)
    (h : Store) (self : ObjectId) (t : Store) :=
  Reflection.Construct.select constructors h (.object 7) source = some (7,n) ∧
  FunctionDispatch.Effects.Collected ops h a 0 [] h ∧
  New strict 7 n [] old h self t ∧
  Reflection.Construct.run constructors ops 0 (construct old) h (.object 7) (.object a) source =
    some (.normal (.object self),t)

theorem reflected {strict old source n a h self t}
    (select : Reflection.Construct.select constructors h (.object 7) source = some (7,n))
    (collected : FunctionDispatch.Effects.Collected ops h a 0 [] h)
    (step : New strict 7 n [] old h self t) :
    Reflected strict old source n a h self t := by
  refine ⟨select,collected,step,?_⟩
  rw [Reflection.Construct.collected select collected,construct,
    FunctionNew.Base.construct_iff.mpr step.1]
  rfl

def arguments (v : V) := ((supplied v).allocate empty).2
def ordinaryResult (v : V) := ((arguments v).allocate (FunctionNew.Base.fresh 0 (.object 6))).2
def nextArgs (v : V) := ((ordinaryResult v).allocate empty).2
def customResult (v : V) := ((nextArgs v).allocate (FunctionNew.Base.fresh 0 (.object 8))).2

def Reflects (strict : Bool) :=
  let t := customResult (.object 9)
  Custom strict ∧
  Reflected strict null none 7 10 (arguments null) 11 (ordinaryResult (.object 7)) ∧
  read (nextArgs (.object 7)) f (.object 7) ∧ read (nextArgs (.object 7)) custom (.object 9) ∧
  Reflected strict (.object 7) (some (.object 9)) 9 12 (nextArgs (.object 7)) 13 t ∧
  t.node 11 = some (FunctionNew.Base.fresh 0 (.object 6)) ∧
  t.node 13 = some (FunctionNew.Base.fresh 0 (.object 8)) ∧
  read t slot (.object 9)

theorem reflects (strict : Bool) : Reflects strict := by
  refine ⟨customized strict,?_,get_iff.mpr rfl,get_iff.mpr rfl,?_,rfl,rfl,get_iff.mpr rfl⟩
  · exact reflected rfl (FunctionDispatch.Effects.collected_iff.mp rfl)
      (constructed _ (get_iff.mpr rfl) rfl rfl)
  · exact reflected rfl (FunctionDispatch.Effects.collected_iff.mp rfl)
      (constructed _ (get_iff.mpr rfl) rfl rfl)

end JsProof.Test262.CallTarget
