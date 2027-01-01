import FlowProxyInvokeRules

/-!
The Test262 proxy machine uses a typed constructor result and a heap
without an explicit array allocation hook. The interpretation below
adds the brand on trap entry and embeds a normal constructor result
as a Value. No operation is required for an unreachable trap, receiver
or construction path. An incomplete profile result cannot certify a run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy.Invocation
open Objects (Outcome Completion)
open Objects.Proxies.Forward (Endpoint listSite)
open Objects.BoundForward (Call Build)

variable {m : Module} {sys : Machine} {s : World} {get : Get}
  {i nt f handler target : Nat} {self : Val} {args : List Val}
  {call : Call Slots} {build : Build Slots}

def mark (h : Heap) : Heap :=
  {h with extra := {h.extra with arrays := (h.nodes.length-1) :: h.extra.arrays}}

theorem array_site (m : Module) (h : Heap) (args : List Val) :
    mark (listSite h (Module.arrayProto m) args).2 = argumentsHeap m h args := by
  simp [mark,listSite,argumentsHeap,ArrayStore.append,Objects.Heap.allocate]

def machine (m : Module) (get : Get) (call : Call Slots) (build : Build Slots) :
    Objects.Proxies.Forward.Machine Slots where
  links := links
  getApply := select m get (key "apply")
  getConstruct := select m get (key "construct")
  call := call
  build := build
  trap := fun h => call (mark h)
  arrayPrototype := Module.arrayProto m

abbrev Result (A : Type) := Option (Outcome Slots A)

def value (q : Result Nat) : Result Val :=
  q.map (Objects.Outcome.map (fun i => .object i))

theorem value_bind {A : Type} (q : Result A) (k : A → Heap → Result Nat) :
    value (q.bind fun a => a.bind k) =
      q.bind fun a => a.bind (fun x h => value (k x h)) := by
  cases q with
  | none => rfl
  | some pair =>
    obtain ⟨tag,h⟩ := pair
    cases tag <;> rfl

theorem check_result {p : Action Val} {q : Result Val} (step : Agrees sys p s q) :
    Agrees sys (Act.bind p objectOnly) s
      (value (q.bind fun a => a.bind Objects.Proxies.Forward.objectResult)) := by
  rw [value_bind]
  apply Agrees.chain step
  intro x h _
  cases x <;> exact Runs.done

def trapWorld (m : Module) (s : World) (args : List Val) : World :=
  {s with heap := argumentsHeap m s.heap args}

theorem enter {next : Nat → Action Val} {q : Result Val}
    (small : args.length ≤ Objects.Arrays.maxLength)
    (inside : Agrees sys (next s.heap.nodes.length) (trapWorld m s args) q) :
    Agrees sys (withArguments m args next) s q := by
  cases q with
  | none =>
    intro out t ran
    exact inside out t ((with_arguments_iff small).mp ran)
  | some pair =>
    obtain ⟨a,h⟩ := pair
    exact (with_arguments_iff small).mpr inside

def TrapMatches (sys : Machine) (m : Module) (call : Call Slots) (s : World)
    (args : List Val) (f handler target : Nat) (tail : Nat → List Val) : Prop :=
  let id := s.heap.nodes.length
  Agrees sys (trap f handler target (tail id)) (trapWorld m s args)
    (call (argumentsHeap m s.heap args) f (.object handler) (.object target :: tail id))

theorem apply_trap
    (ready : args.length ≤ Objects.Arrays.maxLength →
      TrapMatches sys m call s args f handler target (fun id => [self,.object id])) :
    Agrees sys (callTrap m self args f handler target) s
      (Objects.Proxies.Forward.applyTrap (machine m get call build) self args
        s.heap f handler target) := by
  unfold callTrap Objects.Proxies.Forward.applyTrap
  by_cases small : args.length ≤ Objects.Arrays.maxLength
  · simp only [machine,small,guard,↓reduceIte]
    apply enter small
    have eq := array_site m s.heap args
    dsimp only [bind,Option.bind,pure]
    rw [eq]
    exact ready small
  · rw [withArguments,ite_eq_right small]
    simp only [small,guard,↓reduceIte]
    exact Agrees.stops _

theorem construct_trap
    (ready : args.length ≤ Objects.Arrays.maxLength →
      TrapMatches sys m call s args f handler target (fun id => [.object id,.object nt])) :
    Agrees sys (buildTrap m nt args f handler target) s
      (value (Objects.Proxies.Forward.constructTrap (machine m get call build) args nt
        s.heap f handler target)) := by
  unfold buildTrap Objects.Proxies.Forward.constructTrap
  by_cases small : args.length ≤ Objects.Arrays.maxLength
  · simp only [machine,small,guard,↓reduceIte]
    apply enter small
    have eq := array_site m s.heap args
    dsimp only [bind,Option.bind,pure]
    rw [eq]
    exact check_result (ready small)
  · rw [withArguments,ite_eq_right small]
    simp only [small,guard,↓reduceIte]
    exact Agrees.stops _

/-- Only the endpoint delivered by the tested handler chain needs
a call or construction interpretation. -/
def selected (m : Module) (get : Get) (i : Nat) (s : World) (name : Key)
    (endpoint : Endpoint) (h : Heap) : Prop :=
  Objects.Proxies.Forward.route links (select m get name) (i+1) s.heap i =
    some (.normal endpoint,h)

theorem apply_agrees
    (methods : Aligned sys m get (key "apply") (i+1) s i)
    (forward : ∀ j h, selected m get i s (key "apply") (.ordinary j) h →
      Agrees sys (.send (.invoke j self args)) {s with heap := h} (call h j self args))
    (trapped : ∀ f owner target h,
      selected m get i s (key "apply") (.trap f owner target) h →
      args.length ≤ Objects.Arrays.maxLength →
      TrapMatches sys m call {s with heap := h} args f owner target
        (fun id => [self,.object id])) :
    Agrees sys (invoke m i self args) s
      (Objects.Proxies.Forward.call (machine m get call build) (i+1) s.heap i self args) := by
  unfold invoke through Objects.Proxies.Forward.call Objects.Proxies.Forward.through
  apply Agrees.chain (route_agrees methods)
  intro endpoint h reached
  cases endpoint with
  | ordinary j => exact forward j h reached
  | trap f owner target => exact apply_trap (get := get) (build := build) (trapped f owner target h reached)

theorem construct_agrees
    (methods : Aligned sys m get (key "construct") (i+1) s i)
    (forward : ∀ j h, selected m get i s (key "construct") (.ordinary j) h →
      Agrees sys (forwardNew m nt args j) {s with heap := h} (value (build h j args nt)))
    (trapped : ∀ f owner target h,
      selected m get i s (key "construct") (.trap f owner target) h →
      args.length ≤ Objects.Arrays.maxLength →
      TrapMatches sys m call {s with heap := h} args f owner target
        (fun id => [.object id,.object nt])) :
    Agrees sys (construct m i nt args) s
      (value (Objects.Proxies.Forward.construct (machine m get call build)
        (i+1) s.heap i args nt)) := by
  unfold construct through Objects.Proxies.Forward.construct Objects.Proxies.Forward.through
  dsimp only [bind]
  rw [value_bind]
  apply Agrees.chain (route_agrees methods)
  intro endpoint h reached
  cases endpoint with
  | ordinary j => exact forward j h reached
  | trap f owner target =>
    exact construct_trap (get := get) (build := build) (trapped f owner target h reached)

end JsProof.Flow.Proxy.Invocation
