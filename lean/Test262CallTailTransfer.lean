import Test262CallTailEnvironment

/-!
ECMA-262 (2025) §§13.3.6.1–2 and 15.10. Tail position depends on the strict body and the syntactic site. Direct eval also requires the intrinsic function identity. A recursive call spelled eval here invokes an ordinary function. The inherited stack model counts ECMAScript execution contexts at every substep.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallTail
open Values (Number Text)
open GeneratorMeta (V key ascii num unpack repack)
open Objects (Object Descriptor ObjectId)
open Objects.Compound
open EvalCells (Memory Heap)
open WithEval (environment globalScope)
open JsProof.Test262.Runtime (Tokens)
open TemplateTail (Stack Label Within perform minusOne test_zero predecessor limit)

open TemplateTail (Action stages)
open Objects.CallSequence (Target)
open FunctionReturn (enter)
open AnnexProperty (permit)

/-- The getF call sits inside the callee of the outer CallExpression.
Only the outer call is the full expression of a ReturnStatement. -/
inductive Position where
  | driver | initializer | factory | recursive

def tail (strict : Bool) : Position → Bool
  | .recursive => strict
  | _ => false

theorem positions (strict : Bool) :
    tail strict .driver = false ∧ tail strict .initializer = false ∧
    tail strict .factory = false ∧ tail strict .recursive = strict ∧
    tail false .recursive = false := ⟨rfl,rfl,rfl,rfl,rfl⟩

def Program.lookupKind : Program → TemplateTail.Program
  | .factory => .factory
  | _ => .member

def Program.peak (p : Program) := p.lookupKind.extra
def release (p : Program) := stages p.lookupKind [.subtract,.release]
def schedule (p : Program) := stages p.lookupKind [.subtract,.release,.enter]

theorem freed (p : Program) (ks : Stack) :
    perform (release p) (.f::ks) = some ks ∧ perform (schedule p) (.f::ks) = some (.f::ks) :=
  by cases p <;> exact ⟨rfl,rfl⟩

theorem bounded (p : Program) (ks : Stack) :
    Within (ks.length+p.peak) (schedule p) (.f::ks) (.f::ks) := by
  unfold schedule Program.peak
  cases p.lookupKind with
  | member =>
    have h : (Label.f::ks).length ≤ ks.length+1 := Nat.le_refl _
    exact .next h rfl (.next h rfl (.next h rfl (.next (Nat.le_succ _) rfl (.done h))))
  | factory =>
    have h : (Label.f::ks).length ≤ ks.length+2 := Nat.le_succ _
    have k : ks.length ≤ ks.length+2 := Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
    have top : (Label.getF::Label.f::ks).length ≤ ks.length+2 := Nat.le_refl _
    exact .next h rfl (.next h rfl (.next top rfl (.next h rfl
      (.next h rfl (.next k rfl (.done h))))))

/-- Each nonescaping getF is represented by its frame-local closed
environment. Its token is reused only after the old frame is discarded. -/
def localClosure : V := .object 6

def names (p : Program) : FunctionReturn.Env :=
  if p = .factory then [("getF",localClosure)] else []

structure Context where
  world : Heap
  stack : Stack
  function : V
  receiver : V
  bindings : FunctionReturn.Frame
  scope : List Env.Record

def activate (p : Program) (world : Heap) (stack : Stack) (target : Target) (n : Number) :
    Context :=
  ⟨world,stack,target.fn,target.receiver,
    enter true ["n"] [.primitive (.number n)] (names p),p.chain⟩

def current (p : Program) (ks : Stack) (receiver : V) (n : Nat) :=
  activate p (publish p) (.f::ks) ⟨fn,receiver⟩ (.ofNat n)

def factory (c : Context) : Option (Target × Heap) := do
  let callee ← c.bindings.get "getF"
  guard (callee = localClosure)
  let (.normal pair,h) ← CallBase.target (ctx "f") c.scope c.world | none
  pure (⟨pair.fn,.undef⟩,h)

def select (p : Program) (c : Context) : Option (Target × Heap) := do
  if p = .factory then return ← factory c
  let (.normal pair,h) ← CallBase.target (ctx p.name) c.scope c.world | none
  pure (pair,h)

theorem boundNames (p ks r n) :
    (current p ks r n).bindings.get "n" = some (num n) ∧
    (current p ks r n).bindings.get p.name = none ∧
    (current p ks r n).bindings.strict = true :=
  by cases p <;> exact ⟨rfl,rfl,rfl⟩

theorem selected (p ks r n) :
    select p (current p ks r n) = some (⟨fn,p.receiver⟩,publish p) := by
  by_cases isFactory : p = .factory
  · subst p; rfl
  · unfold select
    rw [ite_eq_right isFactory]
    exact repack (direct p) rfl

def directEval (p : Program) (x : V) := p.alias && decide (x = intrinsic)

theorem ordinary (p : Program) : directEval p fn = false := by
  cases p <;> rfl

def transfer (p : Program) (c : Context) : Option Context := do
  let (target,h) ← select p c
  guard (directEval p target.fn = false)
  let .primitive (.number n) ← c.bindings.get "n" | none
  let d ← minusOne n
  guard (target.fn = fn)
  guard (tail c.bindings.strict .recursive = true)
  let stack ← perform (schedule p) c.stack
  pure (activate p h stack target d)

theorem moved (p ks r) (safe : n+1 ≤ limit) :
    transfer p (current p ks r (n+1)) = some (current p ks p.receiver n) := by
  have actual := (boundNames p ks r (n+1)).1
  exact repack (selected p ks r (n+1)) (repack (permit (ordinary p))
    (repack actual (repack (predecessor safe) (repack (permit rfl)
      (repack (permit rfl) (repack (freed p ks).2 rfl))))))

end JsProof.Test262.CallTail
