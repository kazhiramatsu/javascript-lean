import Test262ModuleCacheSyntax

/-!
Static instantiation, followed by a second module evaluation which can
extend the graph. A file reached only by import() may be instantiated
lazily. Preallocating its inaccessible private cells is unobservable
in this grammar. Each lexical initialization is tied to its actual
post-await segment and consumes an uninitialized cell.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.ModuleCache
open Values
open ModuleLive (Env V)
open ModuleTraversal (Trace)

def Body.source (b : Body) : ModuleTraversal.Source :=
  ⟨b.deps,b.pause.toList⟩

def Program.code (p : Program) : ModuleTraversal.Code :=
  p.children.map (fun pair => (pair.1,pair.2.source))

-- The new target, if distinct, is the only dynamically introduced
-- record. A static path reaching it would make this first traversal fail.
def Program.before (p : Program) : ModuleTraversal.Code :=
  if p.client.first = p.client.target then p.code
  else p.code.filter (fun pair => decide (pair.1 ≠ p.client.target))

def Body.commands (b : Body) : ModuleLive.Code :=
  b.deps.map (fun dep => ModuleLive.Cmd.request {name := dep} .effect) ++
  match b.value with
  | none => []
  | some x => [.declaration "x" (.lexical false (.literal x)),.publish "x" "x"]

def Program.graph (p : Program) : ModuleLive.Graph :=
  let binds := if p.client.expected.isSome then
    [ModuleLive.Cmd.declaration "ns" (.lexical true (.literal .undef))]
    else []
  ⟨p.name,.request {name := p.client.first} .effect :: binds⟩ ::
    p.children.map (fun pair => ⟨pair.1,pair.2.commands⟩)

def Program.db (p : Program) := ModuleLive.database p.graph

def segment (p : Program) (s : Env) (name : String) (index : Nat) : Option Env := do
  let child ← p.children.lookup name
  match index,child.pause,child.value with
  | 0,_,_ => return s
  | 1,some _,some v => ModuleLive.initializeValue s ⟨name,"x"⟩ (.scalar v)
  | 1,some _,none => return s
  | _,_,_ => none

def effects (p : Program) : Env → Trace → Option Env
  | s,[] => some s
  | s,(name,i)::xs => do effects p (← segment p s name i) xs

inductive Executes (p : Program) : Env → Trace → Env → Prop where
  | done : Executes p s [] s
  | next : segment p s name i = some u → Executes p u xs t → Executes p s ((name,i)::xs) t

theorem executed {p s trace t} (h : effects p s trace = some t) : Executes p s trace t := by
  induction trace generalizing s with
  | nil => cases h; exact .done
  | cons head xs ih =>
    obtain ⟨name,i⟩ := head
    rw [effects] at h
    obtain ⟨u,step,h⟩ := Objects.Assign.bind_some_iff.mp h
    exact .next step (ih h)

theorem Executes.unique {p s trace t u} (a : Executes p s trace t)
    (b : Executes p s trace u) : t = u := by
  induction a generalizing u with
  | done => cases b; rfl
  | next h _ ih =>
    cases b with
    | next k tail =>
      cases Option.some.inj (h.symm.trans k)
      exact ih tail

theorem no_reinitialization {p : Program} {name child v pause s t}
    (body : p.children.lookup name = some child)
    (assigns : child.value = some v) (awaits : child.pause = some pause)
    (once : segment p s name 1 = some t) : segment p t name 1 = none := by
  simp only [segment,body,assigns,awaits,Option.bind_eq_bind,Option.bind_some] at once ⊢
  unfold ModuleLive.initializeValue at once ⊢
  obtain ⟨slot,_,once⟩ := Objects.Assign.bind_some_iff.mp once
  cases slot with
  | indirect => contradiction
  | direct flag old =>
    cases old with
    | some => contradiction
    | none =>
      cases once
      rw [ModuleLive.here]
      rfl

-- The dynamic import promise is fresh. No child can observe or affect
-- the host reaction. The sole visible object is the target namespace.
abbrev ImportJobs := Async.State String
def space := Async.Outcome.fulfilled (.object 0)

def deliver (q : ImportJobs) (target : String) : Option ImportJobs := do
  let waiting ← q.alloc.subscribe q.fresh target
  waiting.settle q.fresh space

theorem delivered (q : ImportJobs) (target : String) :
    ∃ t, deliver q target = some t ∧ t.queue = q.queue ++ [(target,space)] ∧
      t.lookup q.fresh = some (.settled space) ∧ t.unhandled = q.unhandled := by
  let w := q.alloc.put q.fresh (.pending [target])
  have wait : w.lookup q.fresh = some (.pending [target]) := Async.State.put_here _ _ _
  refine ⟨w.notify q.fresh [target] space,?_,rfl,?_,rfl⟩
  · rw [deliver,Async.State.subscribe_pending q.allocated]
    exact Async.State.settle_pending wait space rfl
  · exact w.put_here _ _

def finish (p : Program) (s : Env) : Bool :=
  match p.client.expected with
  | none => true
  | some d =>
    match ModuleLive.initializeValue s ⟨p.name,"ns"⟩ (.space p.client.target) with
    | none => false
    | some t =>
      match ModuleLive.eval p.db p.name t (.property "ns" "x") with
      | some (.value (.scalar v),_) => Harness.same v d
      | _ => false

inductive Observes (p : Program) (s : Env) : Prop where
  | done : p.client.expected = none → Observes p s
  | read : p.client.expected = some d →
      ModuleLive.initializeValue s ⟨p.name,"ns"⟩ (.space p.client.target) = some t →
      ModuleLive.eval p.db p.name t (.property "ns" "x") = some (.value (.scalar d),u) →
      Observes p s

theorem observed {p s} (ok : finish p s = true) : Observes p s := by
  unfold finish at ok
  cases req : p.client.expected with
  | none => exact .done req
  | some d =>
    simp only [req] at ok
    cases step : ModuleLive.initializeValue s ⟨p.name,"ns"⟩ (.space p.client.target) with
    | none => rw [step] at ok; contradiction
    | some t =>
      simp only [step] at ok
      cases val : ModuleLive.eval p.db p.name t (.property "ns" "x") with
      | none => rw [val] at ok; contradiction
      | some pair =>
        obtain ⟨v,u⟩ := pair
        rw [val] at ok
        cases v with
        | raised => contradiction
        | value x =>
          cases x with
          | scalar v =>
            have eq := (Harness.same_iff v d).mp ok
            cases eq
            exact .read req step val
          | _ => contradiction

end JsProof.Test262.ModuleCache
