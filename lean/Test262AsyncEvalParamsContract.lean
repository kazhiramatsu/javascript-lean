import Test262AsyncEvalParamsCheck

/-!
Each passing client has a concrete FIFO execution and an exact notification trace. The global-slot guarantee quantifies over all permitted initial values. Failure predates local assignment, body entry and iterator creation, independent of the initializer text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncEvalParams
def Client.order : Client → Order
  | .immediate => .exceptionFirst
  | .rejection o => o

def Client.path (c : Client) : Route :=
  let a := Attempt.mk c.order.probes true
  match c with
  | .immediate => .immediate a
  | .rejection .. => .later true a

def Client.jobs : Client → List Job
  | .immediate => []
  | .rejection .. => [(.watch,syntaxRejection),(.report,Async.unitResult)]

def Client.reports (c : Client) : List Async.Value :=
  if c.promise then [Async.undef] else []

theorem observed (c : Client) :
    route c .syntax true (exitKind (!c.promise) true) = some c.path := by
  cases c with
  | immediate => rfl
  | rejection order => cases order <;> rfl

theorem Client.launched (c : Client) {s : World} (h : c.path.driver.launch = some s) :
    s.tasks.lookup 0 = (if c.promise then some (.settled syntaxRejection) else none) ∧
    s.tasks.queue = (if c.promise then [(.watch,syntaxRejection)] else []) ∧
    s.data.signals = [] := by
  cases c with
  | immediate => cases h; exact ⟨rfl,rfl,rfl⟩
  | rejection order => cases h; exact ⟨rfl,rfl,rfl⟩

structure Delivered (c : Client) (s t : World) : Prop where
  execution : AsyncEdge.Execution c.path.driver s c.jobs t
  initial : s.tasks.lookup 0 = (if c.promise then some (.settled syntaxRejection) else none)
  first : s.tasks.queue = (if c.promise then [(.watch,syntaxRejection)] else [])
  before : s.data.signals = []
  checks : t.data.checked = ⟨c.order.probes,true⟩
  signals : t.data.signals = c.reports
  empty : t.tasks.queue = []
  handled : t.tasks.unhandled = []
  fifo : ∃ added, c.jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added
  fuel : ∀ n, c.path.driver.run n = some t ↔ (if c.promise then 2 else 0) ≤ n

theorem delivered (c : Client) : ∃ s t, Delivered c s t := by
  obtain ⟨s,t,trace⟩ := exact_trace c.path
  obtain ⟨initial,first,before⟩ := c.launched trace.launch
  have order : c.path.history = c.jobs := by cases c <;> rfl
  have accepted : c.path.driver.valid t := by
    refine ⟨?_,trace.handled⟩
    change c.path.accept t.data = true
    rw [trace.out,Route.accepted]
    cases c <;> rfl
  have steps := trace.runs
  rw [order] at steps
  have good : AsyncEdge.Execution c.path.driver s c.jobs t := ⟨trace.launch,steps,accepted⟩
  refine ⟨s,t,good,initial,first,before,?_,?_,steps.empty,trace.handled,good.queue,?_⟩
  · rw [trace.out]; cases c <;> rfl
  · rw [trace.out]; cases c <;> rfl
  · intro fuel
    rw [good.replay]
    cases c <;> exact Iff.rfl

structure Effect (p : Program) (d : Inner.Declaration) (old : Global) (r : Result) : Prop where
  issued : p.target.run old = some r
  resolved : p.evaluate old = some p.client.path
  global : r.state.global = old
  writes : r.state.locals = []
  completion : r.completion = exitKind p.target.generator true
  events : r.state.events = p.target.eventsBefore d.name ++
    (if p.target.generator then [.syntaxError] else [.syntaxError,.settle true])

structure Evidence (p : Program) (d : Inner.Declaration) : Prop where
  decoded : Inner.Parsed p.target.text d
  origin : lookup "arguments" p.target.frame = some p.target.position.origin
  waiting : lookup "p" p.target.frame = some .uninitialized
  conflict : ScopeEval.Clash d.name.spelling p.target.interval
  instantiation : ScopeEval.Instantiated false p.target.interval d.name.spelling .syntaxError
  expected : p.expected = .syntax
  channel : p.target.generator = !p.client.promise
  effects : ∀ old, ∃ r, Effect p d old r
  jobs : ∃ s t, Delivered p.client s t

theorem Program.Positive.evidence {p : Program} (ok : p.Positive) :
    ∃ d, Evidence p d := by
  obtain ⟨gen,want,d,read,conflict⟩ := ok
  have failed := (conflict_iff _ _).mpr conflict
  obtain ⟨origin,waiting⟩ := origin p.target
  refine ⟨d,Inner.parsed read,origin,waiting,conflict,.syntaxError conflict,want,gen,
    ?_,delivered p.client⟩
  intro old
  let r := failAt p.target.generator (p.target.begin old d.name)
  have call : p.target.invoke old d = some r := blocked _ _ _ conflict
  refine ⟨r,?_,?_,unchanged_global call,?_,?_,?_⟩
  · rw [Function.run,read]; exact call
  · rw [p.executed read,failed,gen,want]
    exact observed p.client
  · unfold r failAt; cases p.target.generator <;> rfl
  · rw [activation_kind call,failed]; rfl
  · unfold r failAt
    rw [← begin_events p.target old d.name]
    cases p.target.generator with
    | false => exact List.append_assoc _ [Event.syntaxError] [.settle true]
    | true => rfl

end JsProof.Test262.AsyncEvalParams
