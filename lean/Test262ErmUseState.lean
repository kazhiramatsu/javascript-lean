import Test262ErmExceptions
import Test262FunctionAliasChunk

/-!
Sync DisposableStack.use. Intervening registrations preserve the entire heap on null and undefined. A repeated dispose is a second call on the same stack.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmUse
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

open ErmSync (log compare)
open ErmLocal (HookData)

abbrev lex := FunctionAlias.lex

structure Around where
  initial : Nat
  final : Nat
  expected : List Nat
  deriving Repr, Lean.ToExpr

structure Logged where
  method : Method
  expected : List Nat
  deriving Repr, Lean.ToExpr

structure Invalid where
  value : Nat
  data : HookData
  deriving Repr, Lean.ToExpr

structure Program where
  names : List String
  left : Around
  right : Around
  primitive : Nat
  normal : Logged
  first : Invalid
  second : Invalid
  third : Invalid
  again : Logged
  missing : String
  single : ErmExceptions.Fresh
  both : ErmExceptions.Pair
  deriving Repr, Lean.ToExpr

def enter (a : Around) (h : World) : Option (Frame × Nat) := do
  let f ← runLocal .sync ["disposed","stack"] [log,stack .sync] h
  let t ← ResourceEffect.Log.push f.env f.heap "disposed" (num a.initial)
  let i ← resolve ⟨f.env,t⟩ "stack" "use"
  guard (t.extra.stacks i = some (.sync,.pending []))
  pure (⟨f.env,t⟩,i)

theorem entered {a h f i} (ok : enter a h = some (f,i)) :
    (∃ s, runLocal .sync ["disposed","stack"] [log,stack .sync] h = some s ∧
      s.env = f.env ∧ ResourceEffect.Log.push s.env s.heap "disposed" (num a.initial) = some f.heap) ∧
    resolve f "stack" "use" = some i ∧ f.heap.extra.stacks i = some (.sync,.pending []) := by
  obtain ⟨s,init,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,pushed,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨j,member,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,slot,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨⟨s,init,rfl,pushed⟩,member,gate.mp slot⟩

def around (a : Around) (v : V) (h : World) : Option World := do
  let (f,i) ← enter a h
  guard (load .sync f.heap 2 "undefined" = some .undef)
  let (.ok _,t) ← Resources.register (hooks f.env) .sync (.object i) (.use v) f.heap | none
  let u ← ResourceEffect.Log.push f.env t "disposed" (num a.final)
  compare f.env u a.expected

def Around.Passed (a : Around) (v : V) (h t : World) :=
  ∃ f i u, enter a h = some (f,i) ∧ Reads .sync f.heap 2 "undefined" .undef ∧
    Resources.register (hooks f.env) .sync (.object i) (.use v) f.heap = some (.ok v,f.heap) ∧
    ResourceEffect.Log.push f.env f.heap "disposed" (num a.final) = some u ∧
    compare f.env u a.expected = some t

theorem ignored {a v h t} (n : v = .undef ∨ v = .primitive .null)
    (ok : around a v h = some t) : Around.Passed a v h t := by
  obtain ⟨⟨f,i⟩,before,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,undef,rest⟩ := Assign.bind_some_iff.mp rest
  have same := Resources.null_sync (entered before).2.2 n (hooks f.env)
  rw [same] at rest
  dsimp only [Option.bind_eq_bind,Option.bind_some] at rest
  obtain ⟨u,pushed,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨f,i,u,before,load_iff.mp (gate.mp undef),same,pushed,last⟩

def Logged.ops (p : Logged) (twice : Bool) :=
  [log,stack .sync,ErmSync.item true "disposable" p.method,useName "disposable",
    .close "stack" false] ++ if twice then [.close "stack" false] else []

def logged (p : Logged) (twice : Bool) (h : World) : Option World := do
  let f ← runLocal .sync ["disposed","stack","disposable"] (p.ops twice) h
  compare f.env f.heap p.expected

def Logged.Passed (p : Logged) (twice : Bool) (h t : World) : Prop :=
  ∃ init f, ErmLocal.frame .sync ["disposed","stack","disposable"] h = some init ∧
    ResourceEffect.Trace (p.ops twice) init f ∧ compare f.env f.heap p.expected = some t

theorem pushed {p twice h t} (ok : logged p twice h = some t) :
    Logged.Passed p twice h t := by
  obtain ⟨f,body,observed⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨init,start,trace⟩ := local_trace body
  exact ⟨init,f,start,trace,observed⟩

end JsProof.Test262.ErmUse
