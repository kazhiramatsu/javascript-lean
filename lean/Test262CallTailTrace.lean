import Test262CallTailStep

/-!
The helper state is projected separately from the slots modified by the caller. One unit of fuel per invocation of f, including its base case. A resource failure of the evaluator returns none. The named IIFEs enter f directly. Only two sloppy wrappers retain an intervening driver frame.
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

open TemplateTail (helpers initializeHelper installed)
open TemplateCache (global)

inductive Trace (p : Program) (ks : Stack) : Context → Nat → Stop → Prop where
  | done : step p c = some (.done z) → Trace p ks c 0 z
  | again : Transfer p c t n ks → Trace p ks t n z → Trace p ks c (n+1) z

def run (p : Program) : Nat → Context → Option Stop
  | 0,_ => none
  | fuel+1,c => do
    match ← step p c with
    | .done z => pure z
    | .again t => run p fuel t

theorem Trace.exact (path : Trace p ks c n z) (fuel : Nat) :
    run p fuel c = if n < fuel then some z else none := by
  induction path generalizing fuel with
  | done ok =>
    cases fuel with
    | zero => rfl
    | succ =>
      rw [ite_eq_left (Nat.zero_lt_succ _)]
      exact repack ok rfl
  | again moved _ ih =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      simp only [Nat.succ_lt_succ_iff]
      rw [run,moved.dispatch]
      exact ih fuel

theorem Trace.unique (one : Trace p ks c n z) (two : Trace p ks c m u) :
    n = m ∧ z = u := by
  have ne : ∀ {i j a b}, Trace p ks c i a → Trace p ks c j b → ¬i < j := by
    intro i j a b left right before
    have seen := (left.exact j).symm.trans (right.exact j)
    rw [ite_eq_left before,ite_eq_right (Nat.lt_irrefl j)] at seen
    cases seen
  have eq := Nat.le_antisymm (Nat.le_of_not_gt (ne two one)) (Nat.le_of_not_gt (ne one two))
  subst m
  have seen := (one.exact (n+1)).symm.trans (two.exact (n+1))
  rw [ite_eq_left (Nat.lt_succ_self _),ite_eq_left (Nat.lt_succ_self _)] at seen
  exact ⟨rfl,Option.some.inj seen⟩

/-- Every intermediate execution context during every nonterminal
activation is checked, including the nested getF push and return. -/
inductive Bounded (p : Program) (ks : Stack) : Context → Nat → Prop where
  | done : c.stack = .f::ks → Bounded p ks c 0
  | again : Within (ks.length+p.peak) (schedule p) c.stack t.stack →
      step p c = some (.again t) → Bounded p ks t n → Bounded p ks c (n+1)

theorem all_inputs (p ks r) (safe : n ≤ limit) :
    Trace p ks (current p ks r n) n (last p ks) ∧ Bounded p ks (current p ks r n) n := by
  induction n generalizing r with
  | zero => exact ⟨.done (done p ks r),.done rfl⟩
  | succ n ih =>
    have rest := ih p.receiver (Nat.le_of_succ_le safe)
    have moved := proper p ks r safe
    exact ⟨.again moved rest.1,.again moved.peak moved.dispatch rest.2⟩

def callers (p : Program) (ks : Stack) :=
  match p with
  | .dynamic | .localAlias => Label.driver::ks
  | _ => ks

def first (p : Program) :=
  if p.alias then CallBase.target (ctx "f") p.lexicals (publish p)
  else some (.normal ⟨fn,.undef⟩,publish p)

theorem initialCall (p : Program) :
    first p = some (.normal ⟨fn,.undef⟩,publish p) := by
  unfold first
  split
  · rw [← (getFunction p).2.2]
    exact CallBase.located (getFunction p).2.1
  · rfl

def entry (p : Program) (ks : Stack) (g : Object) : Option Context := do
  let (.normal target,h) ← first p | none
  let .primitive (.number n) ← global g "$MAX_ITERATIONS" | none
  pure (activate p h (.f::callers p ks) target n)

def begin (p : Program) (ks : Stack) (n : Nat) :=
  current p (callers p ks) .undef n

theorem started (p ks n) : entry p ks (helpers n) = some (begin p ks n) :=
  repack (initialCall p) (repack (installed n).2 rfl)

def resume (p : Program) (z : Stop) : Option (V × Stack) := do
  let ks ← match p,z.stack with
    | .dynamic,.driver::stack | .localAlias,.driver::stack => some stack
    | .dynamic,_ | .localAlias,_ => none
    | _,stack => some stack
  let (count,_) ← WithEval.fetch (ctx "callCount") [globalScope] globalScope z.world
  guard (count = num 1)
  pure (.undef,ks)

def finalState (p : Program) (ks : Stack) := last p (callers p ks)

theorem resumed (p ks) : resume p (finalState p ks) = some (.undef,ks) :=
  by cases p <;> rfl

def execute (p : Program) (n : Nat) (ks : Stack) (fuel : Nat) := do
  let g ← initializeHelper n
  let c ← entry p ks g
  resume p (← run p fuel c)

structure Execution (p : Program) (n : Nat) (ks : Stack) : Prop where
  helper : initializeHelper n = some (helpers n)
  entry : CallTail.entry p ks (helpers n) = some (begin p ks n)
  trace : Trace p (callers p ks) (begin p ks n) n (finalState p ks)
  bounded : Bounded p (callers p ks) (begin p ks n) n
  result : (finalState p ks).result = .undef
  script : resume p (finalState p ks) = some (.undef,ks)

theorem arbitrary (p ks) (safe : n ≤ limit) : Execution p n ks :=
  let both := all_inputs p (callers p ks) .undef safe
  ⟨(installed n).1,started p ks n,both.1,both.2,rfl,resumed p ks⟩

theorem Execution.budget (actual : Execution p n ks) (fuel : Nat) :
    execute p n ks fuel = if n < fuel then some (.undef,ks) else none := by
  unfold execute
  rw [actual.helper]
  change (CallTail.entry p ks (helpers n) >>= _) = _
  rw [actual.entry]
  change (run p fuel (begin p ks n) >>= resume p) = _
  rw [actual.trace.exact]
  split
  · exact actual.script
  · rfl

end JsProof.Test262.CallTail
