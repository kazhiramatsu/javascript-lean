import Test262DynamicArgumentFinish

/-!
A successful request must suspend with an empty queue and exactly its own continuation. The graph entry matches the converted argument before the host runs the dependency. The namespace identity is the capability id here because each dependency is distinct. Both observations use the live module environment after resumption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgument
open Values
open Objects.Assign (bind_some_iff)

structure Context where
  env : State
  jobs : Machine
  deriving Repr

def paused (s : Pool) (id : Nat) : Bool :=
  match s.queue,s.lookup id with
  | [],some (.pending [.resumeNamespace]) => true
  | _,_ => false

theorem waiting {s id} (h : paused s id = true) :
    s.queue = [] ∧ s.lookup id = some (.pending [.resumeNamespace]) := by
  unfold paused at h
  cases eq : s.queue with
  | cons => rw [eq] at h; cases h
  | nil =>
    rw [eq] at h
    refine ⟨rfl,?_⟩
    cases p : s.lookup id with
    | none => rw [p] at h; cases h
    | some value =>
      rw [p] at h
      cases value with
      | settled => cases h
      | pending xs =>
        match xs with
        | [.resumeNamespace] => rfl
        | [] | .done :: _ | .resumeText :: _ | .resumeNamespace :: _ :: _ => cases h

def advance (caller : String) (strict : Bool) (s : Context)
    (seg : Segment) (dep : Modules.File) : Option Context := do
  let (pending,after) ← seg.query.prepare (patch s.env seg.patch) strict
  let (raw,m) ← operand s.jobs pending
  let cap := allocate m
  let text ← toSpecifier after raw
  guard (decide (Modules.Parse.ascii text = some dep.name))
  let subscribed ← waitFor cap m.pool.fresh
  guard (paused subscribed.pool m.pool.fresh)
  let ns ← load caller dep
  let resumed ← deliver subscribed m.pool.fresh
  guard (seg.first.agrees ns && seg.second.agrees ns)
  return ⟨after,resumed⟩

structure Opening where
  pending : Pending
  raw : Operand
  m : Machine
  text : Text
  subscribed : Machine
  ns : Namespace

structure Checked (caller : String) (strict : Bool) (s : Context)
    (seg : Segment) (dep : Modules.File) (u : Opening) (t : Context) : Prop where
  eval : seg.query.prepare (patch s.env seg.patch) strict = some (u.pending,t.env)
  ready : operand s.jobs u.pending = some (u.raw,u.m)
  cap : (allocate u.m).pool.lookup u.m.pool.fresh = some (.pending [])
  converted : toSpecifier t.env u.raw = some u.text
  requested : Modules.Parse.ascii u.text = some dep.name
  watching : waitFor (allocate u.m) u.m.pool.fresh = some u.subscribed
  quiet : u.subscribed.pool.queue = []
  registered : u.subscribed.pool.lookup u.m.pool.fresh = some (.pending [.resumeNamespace])
  dependency : Loaded caller dep u.ns
  fulfilled : deliver u.subscribed u.m.pool.fresh = some t.jobs
  first : u.ns.read seg.first.key = some (.value (.scalar seg.first.expected))
  second : u.ns.read seg.second.key = some (.value (.scalar seg.second.expected))

theorem advance_sound {caller strict s seg dep t} (h : advance caller strict s seg dep = some t) :
    ∃ u, Checked caller strict s seg dep u t := by
  unfold advance at h
  obtain ⟨⟨pending,after⟩,result,h⟩ := bind_some_iff.mp h
  obtain ⟨⟨raw,m⟩,ready,h⟩ := bind_some_iff.mp h
  obtain ⟨text,convert,h⟩ := bind_some_iff.mp h
  obtain ⟨_,request,h⟩ := bind_some_iff.mp h
  obtain ⟨watching,registered,h⟩ := bind_some_iff.mp h
  obtain ⟨_,quiet,h⟩ := bind_some_iff.mp h
  obtain ⟨ns,linked,h⟩ := bind_some_iff.mp h
  obtain ⟨_,fulfilled,h⟩ := bind_some_iff.mp h
  obtain ⟨_,checks,h⟩ := bind_some_iff.mp h
  cases h
  have values := guard_ok checks
  rw [Bool.and_eq_true] at values
  have atRest := waiting (guard_ok quiet)
  exact ⟨⟨pending,raw,m,text,watching,ns⟩,
    result,ready,m.pool.allocated,convert,of_decide_eq_true (guard_ok request),registered,
    atRest.1,atRest.2,loaded linked,fulfilled,
    Claim.observed values.1,Claim.observed values.2⟩

theorem Checked.delivery {caller strict s seg dep u t}
    (h : Checked caller strict s seg dep u t) :
    let r := namespaceResult u.m.pool.fresh
    let sent := u.subscribed.pool.notify u.m.pool.fresh [.resumeNamespace] r
    sent.queue = [(.resumeNamespace,r)] ∧ t.jobs.pool.queue = [] ∧
      t.jobs.pool.lookup u.m.pool.fresh = some (.settled r) := by
  intro r sent
  have one : sent.queue = [(.resumeNamespace,r)] := by
    change u.subscribed.pool.queue ++ _ = _
    rw [h.quiet]; rfl
  have settled : u.subscribed.pool.settle u.m.pool.fresh r = some sent :=
    Async.State.settle_pending h.registered _ rfl
  obtain ⟨actual,step,queue,table⟩ := received h.fulfilled
  have eq : actual = sent := Option.some.inj (step.symm.trans settled)
  subst actual
  rw [one] at queue
  refine ⟨one,(List.cons.inj queue).2.symm,?_⟩
  have kept : t.jobs.pool.lookup u.m.pool.fresh = sent.lookup u.m.pool.fresh := by
    unfold Async.State.lookup
    rw [table]
  exact kept.trans (u.subscribed.pool.put_here _ _)

end JsProof.Test262.DynamicArgument
