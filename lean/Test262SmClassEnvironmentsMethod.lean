import Test262SmClassEnvironmentsRead

/-!
Construct an instance and look up the ordinary prototype method with the new receiver. This projection is per class. The lexical comparison projection retains both class identities at once. The class name is a strict immutable binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassEnvironments
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open GeneratorMeta (fn)

inductive Method where | write | test | parameter | saved

def Method.name : Method → String
  | .write => "tryBreak"
  | .test | .parameter => "test"
  | .saved => "f"

def Method.arity : Method → Nat | .parameter => 1 | _ => 0

-- Method-resolution projection for an ordinary empty base constructor.
def plain := TargetSuper.proto (some 0) 5
def installed (m : Method) := plain.put (key m.name) (.data (.object 6) true false true)

def shell (x : String) (m : Method) : Store :=
  let t := SmSuperSpread.install FunctionNew.start x 0
  (t.allocate (fn 1 m.name m.arity)).2.setNode 4 (installed m)

def newReceiver (t : Store) := (t.allocate (FunctionNew.Base.fresh 0 (.object 4))).2

structure Dispatch (x : String) (m : Method) : Prop where
  defined : Properties.Applied plain (key m.name) (.full (.data (.object 6) true false true))
    (installed m)
  prototype : (shell x m).node 4 = some (installed m)
  constructorObject : (shell x m).node 5 = some (TargetSuper.constructor x 0 1 4)
  methodObject : (shell x m).node 6 = some (fn 1 m.name m.arity)
  make : SmSuperSpread.Built false [] (shell x m) [] 5 7 (newReceiver (shell x m))
  read : Get deny (newReceiver (shell x m)) 7 (key m.name) (.object 7) 2
    (.normal (.object 6),newReceiver (shell x m))

theorem dispatched (x : String) (m : Method) : Dispatch x m := by
  cases m <;> exact ⟨Properties.define_iff.mp rfl,rfl,rfl,rfl,SmFieldBinding.make_iff.mp rfl,
    get_iff.mpr rfl⟩

def inner (x : String) : ClassBindings.State := (ClassBindings.State.fresh {} (some x)).initialize

theorem captured (x : String) (v : Values.Datum) :
    (ClassBindings.Closure.mk .inside (.read x)).invoke (inner x) = some (.value .constructor,inner x) ∧
    (ClassBindings.Closure.mk .inside (.write x v)).invoke (inner x) = some (.typeError,inner x) :=
  immutable rfl rfl v

def replacement (n : Nat) : Values.Datum := .number (.ofNat n)

def Denied (p : Assign) :=
  p.keyName = p.name ∧ Dispatch p.name .write ∧
    (ClassBindings.Closure.mk .inside (.write p.keyName (replacement p.value))).invoke (inner p.name) =
      some (.typeError,inner p.name)

theorem denied_iff {p : Assign} : decide (p.keyName = p.name) = true ↔ Denied p := by
  rw [decide_eq_true_iff]
  exact ⟨fun same => ⟨same,dispatched ..,by rw [same];exact (captured ..).2⟩,And.left⟩

end JsProof.Test262.SmClassEnvironments
