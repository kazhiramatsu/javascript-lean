import Test262TailPositionRoute

/-!
Preservation of the strict named-function execution. The first projected local frame includes hoisted var x where present. At the call site the body scope has replaced that local or supplied the lexical or catch binding. No body scope survives into the next invocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TailPosition
open GeneratorMeta (V key num ascii)
open Objects (Object)
open TemplateTail (Stack Label Within limit)
open CallTail (Context Transfer)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish)

open CallTail (Stop)

def reached (strict : Bool) (p : Program) := (locate strict p).isSome

theorem reached_iff : reached strict p = true ↔ ∃ r, Reached strict p r := by
  constructor
  · intro ok
    cases found : locate strict p with
    | none => rw [reached,found] at ok; contradiction
    | some route => exact ⟨route,locate_iff.mp found⟩
  · rintro ⟨_,ok⟩
    rw [reached,locate_iff.mpr ok]
    rfl

def dispatch (p : Program) (c : Context) : Option Context := do
  let route ← locate true p
  CallTail.transfer .self (extend route.scope c)

def step (p : Program) (c : Context) : Option CallTail.Result := do
  let entry := extend p.region.entry c
  let .primitive (.number n) ← entry.bindings.get "n" | none
  if n.strictEqual (.ofNat 0) then pure (.done (← CallTail.base entry))
  else pure (.again (← dispatch p c))

theorem projection (s : Local) (c : Context) :
    CallTail.select .self (extend s c) = CallTail.select .self c ∧
    CallTail.transfer .self (extend s c) = CallTail.transfer .self c := by
  cases s with
  | «variable» b => cases b <;> exact ⟨rfl,rfl⟩
  | empty | constant | iteration | caught => exact ⟨rfl,rfl⟩

theorem dispatch_eq (valid : Reached true p route) (c : Context) :
    dispatch p c = CallTail.transfer .self c := by
  rw [dispatch,locate_iff.mpr valid]
  exact (projection route.scope c).2

theorem step_eq (valid : Reached true p route) (c : Context) :
    step p c = CallTail.step .self c := by
  unfold step CallTail.step
  dsimp only
  rw [(untouched _ c).1,dispatch_eq valid]
  rfl

/-- The trace retains both the route through the body and the ordinary transfer. -/
inductive Trace (p : Program) (ks : Stack) : Context → Nat → Stop → Prop where
  | done : step p c = some (.done z) → Trace p ks c 0 z
  | again {route : Path} : Reached true p route → Transfer .self c t n ks →
      step p c = some (.again t) → Trace p ks t n z → Trace p ks c (n+1) z

theorem trace_iff (valid : Reached true p route) :
    Trace p ks c n z ↔ CallTail.Trace .self ks c n z := by
  constructor
  · intro path
    induction path with
    | done ok => rw [step_eq valid] at ok; exact .done ok
    | again _ moved _ _ ih => exact .again moved ih
  · intro path
    induction path with
    | done ok => exact .done ((step_eq valid _).trans ok)
    | again moved _ ih => exact .again valid moved ((step_eq valid _).trans moved.dispatch) ih

def run (p : Program) : Nat → Context → Option Stop
  | 0,_ => none
  | fuel+1,c => do
    match ← step p c with
    | .done z => pure z
    | .again t => run p fuel t

theorem run_eq (valid : Reached true p route) (fuel c) :
    run p fuel c = CallTail.run .self fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ f ih =>
    rw [run,CallTail.run,step_eq valid]
    cases eq : CallTail.step .self c with
    | none => rfl
    | some result =>
      cases result with
      | done _ => rfl
      | again t => exact ih t

theorem activated (valid : Reached true p route) (ks : Stack) (safe : n+1 ≤ limit) :
    let c := CallTail.current .self ks .undef (n+1)
    let d := CallTail.current .self ks .undef n
    let frame := extend route.scope c
    step p c = some (.again d) ∧
    CallTail.select .self frame = some (⟨CallTail.fn,.undef⟩,c.world) ∧
    frame.bindings.get "n" = some (num (n+1)) ∧
    TemplateTail.minusOne (.ofNat (n+1)) = some (.ofNat n) ∧
    TemplateTail.perform (CallTail.release .self) frame.stack = some ks ∧
    Within (ks.length+1) (CallTail.schedule .self) frame.stack d.stack ∧
    d.function = c.function ∧ d.scope = c.scope ∧ d.world = c.world ∧
    d.stack = c.stack ∧ d.receiver = c.receiver ∧
    d.bindings.get "x" = none ∧ d.bindings.get "err" = none := by
  intro c d frame
  have moved := CallTail.proper .self ks .undef safe
  have state := moved.preserved
  exact ⟨(step_eq valid c).trans moved.dispatch,((projection route.scope c).1).trans moved.target,
    ((untouched route.scope c).1).trans moved.actual,moved.argument,moved.release,moved.peak,
    state.1,state.2.1,state.2.2.1,state.2.2.2.1,state.2.2.2.2.1,rfl,rfl⟩

end JsProof.Test262.TailPosition
