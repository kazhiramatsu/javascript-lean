import Test262PromiseTrySyntax

/-!
An invalid capability request is synchronous. A primitive symbol argument is created before validation. A throwing constructor receives a fresh object, then raises a separate exception. Each assertion records its status and failure short-circuits the remaining statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseTry
def fail (s : State) (kind : ExceptionKind) : Thrown :=
  let x := match kind with
    | .typeError => Async.Value.object s.world.nextObject
    | .testError => Async.Value.testError s.world.nextObject
  ⟨kind,x,s.reserve.log (.raised x)⟩

def abort (s : State) : Attempt → Thrown
  | .primitive .symbol =>
    let t := {s.log (.symbol s.symbols) with symbols := s.symbols+1}
    fail (t.log .nonObject) .typeError
  | .primitive (.scalar _) => fail (s.log .nonObject) .typeError
  | .indirectEval => fail (s.log .nonConstructor) .typeError
  | .throwing =>
    let t := s.reserve.log (.custom s.world.nextObject)
    fail t .testError

def Attempt.kind : Attempt → ExceptionKind
  | .throwing => .testError
  | _ => .typeError

def Attempt.start (s : State) : Attempt → List Event
  | .primitive .symbol => [.symbol s.symbols,.nonObject]
  | .primitive (.scalar _) => [.nonObject]
  | .indirectEval => [.nonConstructor]
  | .throwing => [.custom s.world.nextObject]

def Attempt.objects : Attempt → Nat
  | .throwing => 2
  | _ => 1

def Attempt.symbols : Attempt → Nat
  | .primitive .symbol => 1
  | _ => 0

structure Stopped (s : State) (a : Attempt) (x : Thrown) : Prop where
  kind : x.kind = a.kind
  trace : x.state.trace = s.trace ++ (a.start s ++ [.raised x.reason])
  symbols : x.state.symbols = s.symbols + a.symbols
  objects : x.state.world.nextObject = s.world.nextObject + a.objects
  count : x.state.count = s.count
  saved : x.state.saved = s.saved
  tasks : x.state.world.tasks = s.world.tasks
  pair : x.state.world.nextPair = s.world.nextPair
  native : x.state.world.trace = s.world.trace

theorem abort_stops (s : State) (a : Attempt) : Stopped s a (abort s a) := by
  cases a with
  | primitive v => cases v <;> constructor <;> first | rfl | simp only [abort,fail,State.log,State.reserve,Attempt.start,List.append_assoc,List.cons_append,List.nil_append]
  | _ => constructor <;> first | rfl | simp only [abort,fail,State.log,State.reserve,Attempt.start,List.append_assoc,List.cons_append,List.nil_append]

theorem eval_early (s : State) :
    (abort s .indirectEval).state.trace = s.trace ++ [.nonConstructor,
      .raised (.object s.world.nextObject)] := (abort_stops s .indirectEval).trace

theorem primitive_early (s : State) (v : Values.Datum) :
    (abort s (.primitive (.scalar v))).state.trace = s.trace ++ [.nonObject,
      .raised (.object s.world.nextObject)] := (abort_stops s (.primitive (.scalar v))).trace

theorem custom_early (s : State) :
    (abort s .throwing).state.trace = s.trace ++ [.custom s.world.nextObject,
      .raised (.testError (s.world.nextObject+1))] := (abort_stops s .throwing).trace

def probe (s : State) (p : Probe) : Bool × State :=
  let x := abort s p.receiver
  let ok := decide (x.kind = p.expected)
  (ok,{x.state with world := x.state.world.check ok})

def probes (s : State) : List Probe → Bool × State
  | [] => (true,s)
  | p::rest =>
    let (ok,t) := probe s p
    if ok then probes t rest else (false,t)

inductive Checked : State → List Probe → State → Prop where
  | nil (s) : Checked s [] s
  | cons {s p t u ps} : p.receiver.kind = p.expected →
      Stopped s p.receiver (abort s p.receiver) →
      probe s p = (true,t) → Checked t ps u → Checked s (p::ps) u

theorem probe_iff (s : State) (p : Probe) :
    (probe s p).1 = true ↔ p.receiver.kind = p.expected := by
  change decide ((abort s p.receiver).kind = p.expected) = true ↔ _
  rw [(abort_stops s p.receiver).kind,decide_eq_true_eq]

theorem probes_iff (s t : State) (ps : List Probe) :
    probes s ps = (true,t) ↔ Checked s ps t := by
  constructor
  · induction ps generalizing s with
    | nil => intro h; cases h; exact .nil _
    | cons p ps ih =>
      intro h
      rw [probes] at h
      cases test : probe s p with
      | mk b u =>
        rw [test] at h
        cases b with
        | false => cases h
        | true =>
          have matchKind := (probe_iff s p).mp (by rw [test])
          exact .cons matchKind (abort_stops s p.receiver) test (ih _ h)
  · intro h
    induction h with
    | nil => rfl
    | cons _ _ test _ ih =>
      rw [probes,test]
      exact ih

theorem Checked.untouched {s t : State} {ps : List Probe} (run : Checked s ps t) :
    t.world.tasks = s.world.tasks ∧ t.world.nextPair = s.world.nextPair ∧
      t.count = s.count ∧ t.saved = s.saved ∧ t.world.trace = s.world.trace := by
  induction run with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons _ stop test _ ih =>
    have effect := congrArg Prod.snd test
    dsimp only at effect
    rw [← effect] at ih
    exact ⟨ih.1.trans stop.tasks,ih.2.1.trans stop.pair,ih.2.2.1.trans stop.count,
      ih.2.2.2.1.trans stop.saved,ih.2.2.2.2.trans stop.native⟩

end JsProof.Test262.PromiseTry
