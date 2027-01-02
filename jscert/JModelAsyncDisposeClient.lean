import JModelAsyncDisposeSetup

/-!
Connect the synchronous method result to the queue at the same heap.
Run until the scheduler observes an empty queue. A trace retains all
jobs, including arguments, without imposing a preselected fuel bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Disposal
open Test262 AsyncMachine AsyncDispose
open GeneratorMeta (V)
open Flow.Linear (Code effect insist)

variable {W : Type} {w : W} {p : Plan} {main helper : Nat} {c : Cap}
    {h t u v : World} {want : List V}

def beforeJobs (p : Plan) (main : Nat) (cap : Cap) : Code World Unit :=
  (prepare p).bind fun ids =>
  (openRequest p).bind fun made =>
  .read fun s =>
  insist (decide (ids.1 = main ∧ made = cap)) <|
  insist (synchronous p made s) (wait p ids.1 ids.2 made)

theorem initialized :
    Ends (prepare p) empty (main,helper) h ↔ AsyncDispose.start p = some (h,main,helper) := by
  rw [relation,Flow.Linear.runs_iff,prepared]
  cases AsyncDispose.start p with
  | none => constructor <;> intro bad <;> cases bad
  | some pair =>
    obtain ⟨h,m,a⟩ := pair
    constructor <;> intro eq <;> cases eq <;> rfl

theorem waiting : Ends (wait p main helper c) t () u ↔ waitFor p main helper c t = some u := by
  rw [relation,Flow.Linear.runs_iff,subscriptions]
  cases waitFor p main helper c t <;> constructor <;> intro eq <;> cases eq <;> rfl

theorem before_iff : Ends (beforeJobs p main c) empty () u ↔
    ∃ h a t, AsyncDispose.start p = some (h,main,a) ∧ Launched p h c t ∧
      synchronous p c t = true ∧ waitFor p main a c t = some u := by
  rw [beforeJobs,AsyncMachine.bind]
  constructor
  · rintro ⟨⟨m,a⟩,store,init,next⟩
    obtain ⟨d,post,request,rest⟩ := AsyncMachine.bind.mp next
    rw [relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked,decide_eq_true_iff,
      AsyncMachine.checked] at rest
    obtain ⟨⟨same,rfl⟩,sync,run⟩ := rest
    change m = main at same
    cases same
    exact ⟨store,a,post,initialized.mp init,launched.mp request,sync,waiting.mp run⟩
  · rintro ⟨store,a,post,init,request,sync,run⟩
    refine ⟨(main,a),store,initialized.mpr init,AsyncMachine.bind.mpr
      ⟨c,post,launched.mpr request,?_⟩⟩
    rw [relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked,decide_eq_true_iff,
      AsyncMachine.checked]
    exact ⟨⟨rfl,rfl⟩,sync,waiting.mpr run⟩

def Session (w : W) (p : Plan) (want : List V) (u : World) (jobs : List Job) (v : World) :=
  ∃ main cap, AsyncBatch.Path w (processor p want) (beforeJobs p main cap)
    (AsyncDispose.complete p want main cap) empty u jobs v

theorem session : (∃ u jobs, Session w p want u jobs v) ↔ Ran p want v := by
  constructor
  · rintro ⟨first,log,m,cap,h⟩
    obtain ⟨start,ran,ok⟩ := AsyncBatch.path_iff.mp h
    obtain ⟨s,a,t,init,req,sync,wait⟩ := before_iff.mp start
    exact ⟨s,m,a,cap,t,first,init,req,sync,wait,drained_iff.mpr ⟨log,ran⟩,ok⟩
  · rintro ⟨s,m,a,cap,t,first,init,req,sync,wait,ran,ok⟩
    obtain ⟨log,jobs⟩ := drained_iff.mp ran
    exact ⟨first,log,m,cap,AsyncBatch.path_iff.mpr
      ⟨before_iff.mpr ⟨s,a,t,init,req,sync,wait⟩,jobs,ok⟩⟩

theorem receipt {js : List Job} (h : Session w p want u js v) :
    v.extra.deliveries = u.extra.deliveries ++ js ∧ v.extra.tasks.queue = [] ∧
    v.extra.tasks.unhandled = [] ∧ v.extra.reports = [[]] ∧
    v.extra.deliveries.map (fun j => j.1.kind) = p.order ∧ v.extra.assertions = want ∧
    v.extra.approvals = v.extra.reason.toList ∧
    v.extra.calls = [(returnFn,.object p.receiver,[])] := by
  have done : Ran p want v := (session (w:=w)).mp ⟨u,js,h⟩
  obtain ⟨m,cap,path⟩ := h
  exact ⟨history (AsyncBatch.path_iff.mp path).2.1,done.history⟩

def initially (p : Plan) : Option (List Job) := do
  let (h,m,a) ← AsyncDispose.start p
  let (cap,t) ← launch p h
  let u ← waitFor p m a cap t
  return u.extra.deliveries

theorem initial_log (p : Plan) :
    initially p = if p = .absent then none else some [] := by
  cases p with
  | method b => cases b <;> rfl
  | _ => rfl

theorem order {js : List Job} (h : Session w p want u js v) :
    u.extra.deliveries = [] ∧ v.extra.deliveries = js ∧
      js.map (fun j => j.1.kind) = p.order := by
  obtain ⟨done,_,_,_,kinds,_⟩ := receipt h
  obtain ⟨main,cap,path⟩ := h
  obtain ⟨s,a,t,init,req,_,ready⟩ := before_iff.mp (AsyncBatch.path_iff.mp path).1
  have eq := initial_log p
  rw [initially,init] at eq
  dsimp only [Option.bind_eq_bind,Option.bind] at eq
  rw [launch_iff.mpr req] at eq
  dsimp only at eq
  rw [ready] at eq
  have first : u.extra.deliveries = [] := by
    by_cases absent : p = .absent
    · rw [ite_eq_left absent] at eq
      cases eq
    · rw [ite_eq_right absent] at eq
      exact Option.some.inj eq
  rw [first,List.nil_append] at done
  exact ⟨first,done,done ▸ kinds⟩

end JsProof.JSCert.Registered.Disposal
