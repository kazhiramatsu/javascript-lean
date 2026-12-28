import Test262TryCatchDeclaration
import Test262GeneratorMetaEval

/-!
ECMA-262 edition 16 Annex B.3.4. The grammar exception is only for a single binding identifier. The var slot is instantiated outside the handler. Each initializer resolves the name in the current lexical chain, which starts with the fresh catch binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexCatch
open TryCatch (Action World Frame V write context enter catchAs fetch global realm)
open GeneratorMeta (unpack repack)
open Values (Text)

def updated (s : World) (name : String) (old next : V) (rest : Frame) :=
  enter s ((name,next)::(name,old)::rest)

theorem write_local (strict name old v rest s) :
    write strict name v (enter s ((name,old)::rest)) =
      some (updated s name old v rest) := by
  have localCell : (context strict name).load (enter s ((name,old)::rest)) 1 = some old := by
    change TryCatch.lookup name ((name,old)::rest) = some old
    rw [TryCatch.lookup,ite_eq_left rfl]
  apply TryCatch.wrote_iff.mpr
  refine ⟨.frame 1,_,Objects.Compound.Env.Resolves.found
    (t := enter s ((name,old)::rest)) ?_,rfl⟩
  rw [Objects.Compound.Env.has,localCell]
  rfl

def declare (strict : Bool) (name : String) (v : V) : Action := fun s => do
  let t ← write strict name v s
  pure (.normal none,t)

theorem catch_initializer (strict name old v s) :
    catchAs name (declare strict name v) old s = some (.normal none,s) :=
  TryCatch.exit_iff.mpr ⟨_,repack (write_local strict name old v [] s) rfl,rfl⟩

theorem caught (strict name old v s) :
    TryFlow.Execution .undef (TryFlow.raise old)
      (some (catchAs name (declare strict name v))) none s (.normal (some .undef),s) :=
  TryFlow.caught (e := .normal none) rfl (catch_initializer strict name old v s)

def stringValue (x : Text) : V := .primitive (.text x)

structure Redeclared where
  closure : Bool
  before : Text
  initializer : Text
  expected : Text
  deriving Lean.ToExpr

def outer (closure : Bool) (value : V) :=
  let functions := if closure then [global "capturedFoo" (.object 10)] else []
  realm (functions ++ [global "foo" value]) [] {}

def inspect (strict closure : Bool) (h : World) : Option V := do
  if closure then
    let .object 10 ← fetch strict "capturedFoo" h | none
    let .ok v ← TryFlow.discharge (V := V) .undef (.returned
      (← fetch strict "foo" (enter h []))) | none
    pure v
  else fetch strict "foo" h

def simple (strict : Bool) (p : Redeclared) : Option V := do
  let g ← write strict "foo" (stringValue p.before) (outer p.closure .undef)
  let t ← TryCatch.accept (TryFlow.raise (.object 3))
    (catchAs "foo" (declare strict "foo" (stringValue p.initializer))) g
  inspect strict p.closure t

theorem outer_retained (strict p) : simple strict p = some (stringValue p.before) := by
  have put : write strict "foo" (stringValue p.before) (outer p.closure .undef) =
      some (outer p.closure (stringValue p.before)) := by
    cases p.closure <;> cases strict <;> rfl
  refine repack put (repack (TryCatch.accept_iff.mpr ⟨_,caught ..⟩) ?_)
  cases p.closure <;> cases strict <;> rfl

end JsProof.Test262.AnnexCatch
