import Test262UsingThenJobs

/-!
The source-bound success path needs three different jobs in order. The first resolving pair remains spent while its promise is pending. The job creates a fresh pair for the same destination. Only its first attempt settles the awaited promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingThen
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseMethod (World Job)

def ready (p : Program) : World :=
  { nextObject := returned.nodes.length, nextPair := 3, claimed := [1]
    methods := [(receiver,.callable p.response.method)]
    tasks := { fresh:=3
               table:=[(0,.pending [.reaction bridge finish]),(2,.pending []),
                       (1,.pending [awaitTag]),(1,.pending []),(0,.pending [])]
               queue:=[PromiseMethod.deferredJob 1 receiver p.response.method] }
    trace := [.claim awaited (.fulfilled receiver),.get receiver,
              .deferred 1 receiver,.install 1 0,.install 0 2] }
def resolveSite (p : Program) := ((PromiseMethod.pop (ready p)).log
  (.dispatch awaited.dest receiver)).issue
def commit (s : World) (cap : PromiseMethod.Pair) (r : Async.Outcome)
    (links : List PromiseMethod.Tag) : World :=
  { (s.claim cap r).log (.settle cap.dest r) with
    tasks := s.tasks.notify cap.dest links r }

def resultOf (p : Program) : Async.Outcome :=
  match p.response with
  | .raise => .rejected (.scalar (.flag true))
  | _ => Async.unitResult

def settled (p : Program) :=
  match p.response with
  | .idle => resolveSite p
  | _ => commit (resolveSite p) resolver (resultOf p) [awaitTag]

def resumed (p : Program) :=
  commit (PromiseMethod.pop (settled p)) worker (resultOf p) [.reaction bridge finish]

def completed (p : Program) :=
  let r := resultOf p
  let s := (PromiseMethod.pop (resumed p)).log (.handler 2 r)
  let t := (s.log (.argumentCount 1)).report (PromiseMethod.value r)
  commit t bridge Async.unitResult []

structure Pending (p : Program) : Prop where
  get : load p = some (PromiseMethod.install root.allocate receiver
    (.callable p.response.method))
  started : start p = some (ready p)
  order : (ready p).trace = [.claim awaited (.fulfilled receiver),.get receiver,
    .deferred awaited.dest receiver,.install 1 0,.install 0 2]
  held : (ready p).tasks.lookup 1 = some (.pending [awaitTag])
  onlyJob : (ready p).tasks.queue = [PromiseMethod.deferredJob 1 receiver p.response.method]
  spent : ∀ later, (ready p).attempt awaited later = some (ready p)
  pair : (ready p).pair awaited.dest = resolver
  fresh : (ready p).claimed.contains resolver.token = false

theorem pending (p : Program) : Pending p := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact PromiseMethod.ignored rfl
  · rfl
  · rfl

structure Completed (p : Program) : Prop where
  returned : ∃ explicitArgument, p.response = .resolve explicitArgument ∧
    resolverArgument (if explicitArgument then [.undef] else []) = .undef
  dispatch : engine.step (ready p) = some (settled p)
  applied : (resolveSite p).attempt resolver Async.unitResult = some (settled p)
  once : ∀ later, (settled p).attempt resolver later = some (settled p)
  waiting : (settled p).tasks.queue = [(awaitTag,Async.unitResult)]
  wake : engine.step (settled p) = some (resumed p)
  output : (resumed p).tasks.lookup 0 = some (.settled Async.unitResult)
  observe : (resumed p).tasks.queue = [(.reaction bridge finish,Async.unitResult)]
  report : engine.step (resumed p) = some (completed p)
  replay : Reactions.Runs engine (ready p) (trace p) (completed p)
  done : (completed p).host.reports = [Async.undef]
  clean : (completed p).tasks.unhandled = []
  accepted : (completed p).verdict = .complete

theorem replay_steps {e : Reactions.Engine World Job} {s t u w : World} {a b c : Job}
    (q1 : e.queue s = [a]) (a1 : e.step s = some t)
    (q2 : e.queue t = [b]) (a2 : e.step t = some u)
    (q3 : e.queue u = [c]) (a3 : e.step u = some w) (q4 : e.queue w = []) :
    Reactions.Runs e s [a,b,c] w := by
  rw [Reactions.Engine.step,q1] at a1
  rw [Reactions.Engine.step,q2] at a2
  rw [Reactions.Engine.step,q3] at a3
  exact .next q1 (t:=t) a1 (.next q2 (t:=u) a2 (.next q3 (t:=w) a3 (.idle q4)))

theorem completedResolve (b : Bool) : Completed ⟨.resolve b⟩ := by
  let p : Program := ⟨.resolve b⟩
  have first : (resolveSite p).attempt resolver Async.unitResult = some (settled p) := rfl
  have a1 : engine.step (ready p) = some (settled p) := rfl
  have a2 : engine.step (settled p) = some (resumed p) := rfl
  have a3 : engine.step (resumed p) = some (completed p) := rfl
  have q2 : engine.queue (settled p) = [(awaitTag,Async.unitResult)] := rfl
  have q3 : engine.queue (resumed p) = [(.reaction bridge finish,Async.unitResult)] := rfl
  exact ⟨⟨b,rfl,missing_argument b⟩,a1,first,PromiseMethod.resolve_once first,
    q2,a2,rfl,q3,a3,replay_steps (pending p).onlyJob a1 q2 a2 q3 a3 rfl,rfl,rfl,rfl⟩

theorem rejected :
    run ⟨.raise⟩ = some (completed ⟨.raise⟩) ∧
    (completed ⟨.raise⟩).host.reports = [.scalar (.flag true)] ∧
    (completed ⟨.raise⟩).verdict = .failure ∧ verify ⟨.raise⟩ = false :=
  ⟨by kernel_rfl,rfl,rfl,rfl⟩

theorem suspended :
    run ⟨.idle⟩ = some (settled ⟨.idle⟩) ∧
    (settled ⟨.idle⟩).tasks.queue = [] ∧
    (settled ⟨.idle⟩).tasks.lookup 1 = some (.pending [awaitTag]) ∧
    (settled ⟨.idle⟩).verdict = .missing ∧ verify ⟨.idle⟩ = false :=
  ⟨by kernel_rfl,rfl,rfl,rfl,rfl⟩

theorem decision (p : Program) :
    verify p = true ↔ ∃ b, p.response = .resolve b := by
  obtain ⟨r⟩ := p
  cases r with
  | resolve b => exact ⟨fun _ => ⟨b,rfl⟩,fun _ => rfl⟩
  | raise => constructor <;> first | intro h;rw [rejected.2.2.2] at h;cases h | rintro ⟨_,h⟩;cases h
  | idle => constructor <;> first | intro h;rw [suspended.2.2.2.2] at h;cases h | rintro ⟨_,h⟩;cases h

theorem complete_iff (p : Program) :
    verify p = true ↔ ∃ s, run p = some s ∧ s.verdict = .complete := by
  constructor
  · intro ok
    obtain ⟨b,e⟩ := (decision p).mp ok
    obtain ⟨r⟩ := p
    change r = .resolve b at e
    subst r
    let p : Program := ⟨.resolve b⟩
    have h := completedResolve b
    refine ⟨completed p,?_,h.accepted⟩
    change run p = _
    rw [run,(pending p).started]
    exact h.replay.replay 0
  · rintro ⟨s,h,ok⟩
    obtain ⟨r⟩ := p
    cases r with
    | resolve => rfl
    | idle =>
      rw [suspended.1] at h
      cases h
      rw [suspended.2.2.2.1] at ok
      cases ok
    | raise =>
      rw [rejected.1] at h
      cases h
      rw [rejected.2.2.1] at ok
      cases ok

def Passed (p : Program) : Prop :=
  (∀ mode, Local mode) ∧ Invoked ∧ Pending p ∧ Completed p ∧
    (∃ s, run p = some s ∧ s.verdict = .complete) ∧
    ∀ v : V, let (rest,h) := Resources.continueWith 39 tail (.ok v) true returned
      h = returned ∧ rest.hasAwaited = true ∧ Resources.next rest = .done (.ok .undef)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨r⟩ := p
  obtain ⟨b,e⟩ := (decision _).mp ok
  change r = .resolve b at e
  subst r
  exact ⟨locals,invoked,pending _,completedResolve b,(complete_iff _).mp ok,continued⟩

end JsProof.Test262.UsingThen
