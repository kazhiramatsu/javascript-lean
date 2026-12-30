import Test262ErmFlow
import Test262UsingRun

/-!
Null and undefined registers have no sync disposer. The async case retains an await-only entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmSync
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

abbrev lex := ErmFlow.lex

structure Check where
  append : Nat
  expected : List Nat
  deriving Lean.ToExpr, Repr

structure Pair where
  x : Method
  y : Method
  deriving Lean.ToExpr, Repr

inductive Program where
  | nullish (first second : Check)
  | move (logged : Pair) (expected : List Nat) (returned : Pair)
  deriving Lean.ToExpr, Repr

def realm := ResourceEffect.realm .sync
def log := ResourceEffect.Op.variableDef "disposed" .array

def compare (env : Env) (t : World) (ns : List Nat) : Option World := do
  let z ← ResourceEffect.compare ⟨env,t⟩ false "disposed" (ErmFlow.values ns)
  pure z.heap

theorem compared {env t ns u} (ok : compare env t ns = some u) :
    ∃ z, ResourceEffect.compare ⟨env,t⟩ false "disposed" (ErmFlow.values ns) = some z ∧
      u = z.heap := by
  obtain ⟨z,read,last⟩ := Assign.bind_some_iff.mp ok
  cases last
  exact ⟨z,read,rfl⟩

def Nullish (v : V) : Prop := v = .primitive .null ∨ v = .undef

theorem optional {v} (n : Nullish v) (env : Env) (h : World) :
    Resources.select (hooks env) .sync v h = some (.normal none,h) ∧
    Resources.select (hooks env) .async v h = some (.normal (some .awaitOnly),h) := by
  rcases n with rfl | rfl <;> exact ⟨rfl,rfl⟩

def skip (v : V) (c : Check) (h : World) : Option World := do
  let f ← runLocal .sync ["disposed","x"] [log] h
  let (.normal none,t) ← Resources.select (hooks f.env) .sync v f.heap | none
  let u ← ResourceEffect.assign {f with heap := t} "x" v
  let a ← ResourceEffect.Log.push u.env u.heap "disposed" (num c.append)
  let (.ok .undef,z) ← UsingRun.dispose u.env .sync [] (.ok .undef) a | none
  compare u.env z c.expected

def Skipped (v : V) (c : Check) (h t : World) : Prop :=
  ∃ f u z, runLocal .sync ["disposed","x"] [log] h = some f ∧
    Resources.select (hooks f.env) .sync v f.heap = some (.normal none,f.heap) ∧
    ResourceEffect.assign f "x" v = some u ∧
    ResourceEffect.Log.push u.env u.heap "disposed" (num c.append) = some z ∧
    UsingRun.dispose u.env .sync [] (.ok .undef) z = some (.ok .undef,z) ∧
    compare u.env z c.expected = some t

theorem skipped {v c h t} (n : Nullish v) (ok : skip v c h = some t) :
    Skipped v c h t := by
  rw [skip] at ok
  obtain ⟨f,started,rest⟩ := Assign.bind_some_iff.mp ok
  have noneSelected := (optional n f.env f.heap).1
  rw [noneSelected] at rest
  dsimp only [Option.bind_eq_bind,Option.bind_some] at rest
  obtain ⟨u,bound,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨z,write,rest⟩ := Assign.bind_some_iff.mp rest
  exact ⟨f,u,z,started,noneSelected,bound,write,rfl,rest⟩

end JsProof.Test262.ErmSync
