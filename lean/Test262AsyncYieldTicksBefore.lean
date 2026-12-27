import Test262AsyncYieldTicksQueue

/-!
Check the actual queue before comparison. Changing the expected array cannot influence the earlier ordinary heap, deliveries, requests or reaction order. The input to the compare reaction is the length returned by the last timer push.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldTicks
def labels : Form → List Tag
  | .endings => [.tick1,.g1,.g2,.tick2,.g3,.g4]
  | .plain => [.start,.tick1,.getThen,.tick2]
  | .delegated => [.start,.tick1,.getThen,.tick2,.getReturn,.getThen,.tick3]

def beforePath : Form → List Task
  | .endings => [.tick 1 .tick1,.observer 0 6 .g1,.observer 1 8 .g2,
    .resume (.explicit 9 2),.resume (.explicit 12 3),.tick 2 .tick2,
    .observer 2 11 .g3,.observer 3 14 .g4]
  | .plain => [.tick 1 .tick1,.resume (.initial 5 false),.tick 2 .tick2,
    .resume (.argument 5 false)]
  | .delegated => [.tick 1 .tick1,.resume (.initial 6 true),.tick 2 .tick2,
    .resume (.argument 6 true),.tick 3 .tick3,.resume (.missing 6)]

def slot : Form → Nat
  | .delegated => 4
  | _ => 3

def history (f : Form) : List Task :=
  beforePath f ++ [.compare (slot f),.notify (slot f + 1)]

def budget (f : Form) : Nat := (beforePath f).length + 2

def replies : Form → List Reply
  | .endings => [complete undef,complete undef,complete undef,complete undef]
  | .plain => [⟨num 123,false⟩,complete (.object 0)]
  | .delegated => [⟨undef,false⟩,complete (.object 0)]

def operandLength : Form → Nat
  | .endings => 4
  | .plain => 4
  | .delegated => 7

def compareJob (f : Form) : Job := (.compare (slot f),.fulfilled (num (operandLength f)))

def walk (d : Driver) : Nat → Option World
  | 0 => d.launch
  | n+1 => do d.engine.step (← walk d n)

def checkpoint (f : Form) : World :=
  (walk (driver ⟨f,[]⟩) (beforePath f).length).getD ⟨{},{}⟩

theorem walk_run {d : Driver} {n : Nat} {t : World} (h : walk d n = some t) (m : Nat) :
    d.run (n + m) = d.engine.run t m := by
  induction n generalizing t m with
  | zero =>
    change d.launch = some t at h
    rw [Nat.zero_add,AsyncEdge.Driver.run,h]
    rfl
  | succ n ih =>
    rw [walk] at h
    obtain ⟨s,first,step⟩ := AsyncEdge.bind_some h
    change d.engine.step s = some t at step
    rw [Nat.succ_add,← Nat.add_succ,ih first (m+1)]
    cases q : d.engine.queue s with
    | nil => rw [Reactions.Engine.step,q] at step; contradiction
    | cons j js =>
      rw [Reactions.Engine.next q]
      rw [Reactions.Engine.step,q] at step
      change d.engine.handle (d.engine.pop s) j = some t at step
      rw [step]
      rfl

theorem walk_to (p : Program) :
    walk (driver p) (beforePath p.form).length = some (checkpoint p.form) := by
  obtain ⟨f,e⟩ := p
  cases f <;> rfl

theorem independent (p : Program) :
    (driver p).run (budget p.form) = (driver p).engine.run (checkpoint p.form) 2 :=
  walk_run (walk_to p) 2

theorem before_comparison (f : Form) :
    (checkpoint f).tasks.queue = [compareJob f] ∧
    (checkpoint f).data.heap.extra = labels f ∧
    (checkpoint f).data.path = beforePath f ∧
    (checkpoint f).data.replies = replies f ∧
    (checkpoint f).data.pending = none ∧
    (checkpoint f).data.done = [] ∧ (checkpoint f).data.compared = none := by
  cases f <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncYieldTicks
