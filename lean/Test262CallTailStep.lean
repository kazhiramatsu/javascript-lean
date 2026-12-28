import Test262CallTailTransfer

/-!
Only the base case writes the global count. Every recursive transfer keeps the same captured scope, count, function and older stack. The receiver can change on the first with transfer.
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

open Compound.ArithmeticNumber (sum)

structure Stop where
  world : Heap
  stack : Stack
  result : V

inductive Result where
  | done (last : Stop)
  | again (after : Context)

def base (c : Context) : Option Stop := do
  let .f::ks := c.stack | none
  let (.primitive (.number old),h) ← WithEval.fetch (ctx "callCount") c.scope globalScope c.world | none
  let value ← sum old (.ofNat 1)
  let (.normal (),t) ← Env.write (ctx "callCount") h globalScope (.primitive (.number value)) | none
  pure ⟨t,ks,.undef⟩

def step (p : Program) (c : Context) : Option Result := do
  let .primitive (.number n) ← c.bindings.get "n" | none
  if n.strictEqual (.ofNat 0) then pure (.done (← base c))
  else pure (.again (← transfer p c))

def after (p : Program) : Heap :=
  let h := publish p
  let g := (h.nodes.headD {}).put (key "callCount") (.data (num 1) true true false)
  ⟨g :: h.nodes.tail,h.extra⟩

def last (p : Program) (ks : Stack) : Stop := ⟨after p,ks,.undef⟩

theorem initialCount (p : Program) :
    WithEval.fetch (ctx "callCount") p.chain globalScope (publish p) =
      some (num 0,publish p) := by cases p <;> rfl

theorem countOnce (p : Program) :
    Env.write (ctx "callCount") (publish p) globalScope (num 1) =
      some (.normal (),after p) := by cases p <;> rfl

theorem finalCount (p : Program) :
    WithEval.fetch (ctx "callCount") [globalScope] globalScope (after p) =
      some (num 1,after p) := by cases p <;> rfl

theorem increment : sum (.ofNat 0) (.ofNat 1) = some (.ofNat 1) := by decide +kernel

theorem terminal (p ks r) : base (current p ks r 0) = some (last p ks) := by
  exact repack (initialCount p) (repack increment (repack (countOnce p) rfl))

theorem done (p ks r) :
    step p (current p ks r 0) = some (.done (last p ks)) := by
  exact repack (boundNames p ks r 0).1 (repack (terminal p ks r) rfl)

theorem again (p ks r) (safe : n+1 ≤ limit) :
    step p (current p ks r (n+1)) = some (.again (current p ks p.receiver n)) := by
  refine repack (boundNames p ks r (n+1)).1 ?_
  change (if (Number.ofNat (n+1)).strictEqual (.ofNat 0) then
      (do pure (.done (← base (current p ks r (n+1))) : Result))
    else (do pure (.again (← transfer p (current p ks r (n+1))) : Result))) = _
  rw [ite_eq_right (fun eq => Nat.succ_ne_zero n ((test_zero safe).mp eq))]
  exact repack (moved p ks r safe) rfl

structure Transfer (p : Program) (c t : Context) (n : Nat) (ks : Stack) : Prop where
  pre : c.world = publish p ∧ c.stack = .f::ks ∧ c.function = fn
  actual : c.bindings.get "n" = some (num (n+1))
  strict : c.bindings.strict = true ∧ c.scope = p.chain
  target : select p c = some (⟨fn,p.receiver⟩,publish p)
  ordinary : directEval p fn = false
  argument : minusOne (.ofNat (n+1)) = some (.ofNat n)
  release : perform (CallTail.release p) c.stack = some ks
  peak : Within (ks.length+p.peak) (schedule p) c.stack t.stack
  dispatch : step p c = some (.again t)
  next : t = current p ks p.receiver n

theorem proper (p ks r) (safe : n+1 ≤ limit) :
    Transfer p (current p ks r (n+1)) (current p ks p.receiver n) n ks :=
  ⟨⟨rfl,rfl,rfl⟩,(boundNames p ks r (n+1)).1,⟨rfl,rfl⟩,selected p ks r _,
    ordinary p,predecessor safe,(freed p ks).1,bounded p ks,again p ks r safe,rfl⟩

theorem Transfer.preserved (t : Transfer p c d n ks) :
    d.function = c.function ∧ d.scope = c.scope ∧ d.world = c.world ∧
    d.stack = c.stack ∧ d.receiver = p.receiver ∧
    WithEval.fetch (ctx "callCount") d.scope globalScope d.world = some (num 0,d.world) := by
  rw [t.next,t.pre.2.2,t.strict.2,t.pre.1,t.pre.2.1]
  exact ⟨rfl,rfl,rfl,rfl,rfl,initialCount p⟩

end JsProof.Test262.CallTail
