import ObjectReflectConstruct
import Test262ReflectAbrupt

/-! A single fresh ordinary function declaration reserves the next
object identity. The Script fragment only observes abrupt paths before
[[Construct]]. A normal length conversion is outside the fragment. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectConstruct
open Objects
open Objects.Reflection
open ReflectAbrupt (Store State V Expected Argument Caught Reply)

inductive Code where
  | functionDecl (name : String)
  | ordinary (name : String)
  | getter (name : String)
  | check (expected : Expected) (args : List Argument)
  deriving Repr, Lean.ToExpr

def fn := ReflectAbrupt.fresh.nodes.length

def declare (name : String) : Store :=
  let (i,t) := ReflectAbrupt.fresh.allocate ReflectAbrupt.empty
  {t with extra := {t.extra with locals := [(name,i)]}}

def enabled (_ : Store) (i : ObjectId) :=
  (i == fn) && ClassDefinition.Callable.ordinary.constructor

theorem target (name : String) :
    (declare name).extra.locals = [(name,fn)] ∧ enabled (declare name) fn = true ∧
      ClassDefinition.Constructible .ordinary :=
  ⟨rfl,rfl,.ordinary⟩

def reads : ArraySearch.Ops State :=
  ArraySearch.ordinary ReflectAbrupt.calls (fun _ _ => none) (fun _ _ => none)

theorem length_getter {h t : Store} {j : ObjectId} {e : Option V}
    (get : Objects.Get ReflectAbrupt.calls h j Assign.lengthKey (.object j) h.nodes.length
      (FunctionDispatch.Effects.failure e,t)) (budget : Nat) (build : BoundForward.Build State) :
    Construct.run enabled reads budget build h (.object fn) (.object j) none =
      some (FunctionDispatch.Effects.failure e,t) :=
  Construct.failed (Construct.omitted (i := fn) rfl) (.inl (get_iff.mp get)) build

def inputs : List V → Option (V × V × Option V)
  | [x,y] => some (x,y,none)
  | [x,y,n] => some (x,y,some n)
  | _ => none

def supported : V → Bool
  | .object i => i != fn
  | _ => true

def attempt (h : Store) (expected : Expected) (args : List Argument) : Option Store := do
  let (vs,s) ← ReflectAbrupt.evaluate h args
  let (target,array,n) ← inputs vs
  guard (supported array)
  let out ← Construct.run enabled reads 0 Construct.stop s target array n
  ReflectAbrupt.handles expected out

def Abrupt (h : Store) (expected : Expected) (args : List Argument) (t : Store) : Prop :=
  ∃ vs s target array n out, ReflectAbrupt.Evaluated h args vs s ∧
    inputs vs = some (target,array,n) ∧ supported array = true ∧
    (∀ build, Construct.run enabled reads 0 build s target array n = some out) ∧
    Caught expected out t

theorem abrupt_iff {h t : Store} {expected : Expected} {args : List Argument} :
    attempt h expected args = some t ↔ Abrupt h expected args t := by
  constructor
  · intro ok
    obtain ⟨⟨vs,s⟩,eval,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨x,y,n⟩,shape,available⟩ := Assign.bind_some_iff.mp more
    obtain ⟨allowed,checked⟩ := DescriptorScripts.guard_then.mp available
    obtain ⟨out,run,caught⟩ := Assign.bind_some_iff.mp checked
    exact ⟨vs,s,x,y,n,out,ReflectAbrupt.evaluated_iff.mp eval,shape,allowed,
      Construct.independent run,ReflectAbrupt.handled caught⟩
  · rintro ⟨vs,s,x,y,n,out,eval,shape,allowed,run,caught⟩
    exact Assign.bind_some_iff.mpr ⟨_,ReflectAbrupt.evaluated_iff.mpr eval,
      Assign.bind_some_iff.mpr ⟨_,shape,DescriptorScripts.guard_then.mpr ⟨allowed,
        Assign.bind_some_iff.mpr ⟨out,run _,ReflectAbrupt.handles_iff.mpr caught⟩⟩⟩⟩

end JsProof.Test262.ReflectConstruct
