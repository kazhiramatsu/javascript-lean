import Test262ResourceTurnRead

/-! The nullish path is connected to the actual records registered
by use. The empty and nonempty paths share the same reaction logic
and differ only at the next step of DisposeResources. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.ResourceTurn
open Objects ResourceQueue
open GeneratorMeta (V key ascii num flag str)

def Use.argument : Use → Option V
  | .absent => none
  | .nullish => some (.primitive .null)
  | .undef => some .undef

def setup (mode : Use) : Option (ObjectId × State) := do
  let (i,h) ← ResourceConstruct.instanceObject .async (ResourceBuiltin.realm .async)
  let some value := mode.argument | return (i,{world := h})
  guard (ResourceStack.load .async h i "use" = some (.object 8))
  let (.ok _,t) ← Resources.register (ResourceStack.hooks .async) .async (.object i) (.use value) h
    | none
  return (i,{world := t})

def Use.records : Use → List Resources.Entry
  | .absent => []
  | .nullish | .undef => [.awaitOnly]

theorem prepared (m : Use) :
    ∃ i s, setup m = some (i,s) ∧
      s.world.extra.stacks i = some (.async,.pending m.records) ∧
      s.jobs.queue = [] ∧ s.jobs.unhandled = [] := by
  cases m <;> exact ⟨_,_,rfl,rfl,rfl,rfl⟩

def discharge (out : Nat) (s : State) (entries : List Resources.Entry) : Option State := do
  match Resources.next {todo := entries} with
  | .done (.ok (.primitive .undef)) => settle s out
  | .wait rest =>
    let .done (.ok (.primitive .undef)) := Resources.next rest | none
    let (p,t) ← resolved s
    subscribe t p (.complete out)
  | _ => none

theorem immediate (out : Nat) (s : State) :
    discharge out s [] = settle s out := rfl

theorem delayed (n out : Nat) (s : State) :
    discharge out s (List.replicate (n+1) .awaitOnly) =
      (resolved s).bind (fun r => subscribe r.2 r.1 (.complete out)) := by
  rw [discharge,(Resources.exactly_one n (.ok .undef)).1]
  rfl

def start (i : ObjectId) (s : State) : Option (Nat × State) := do
  guard (ResourceStack.load .async s.world i "disposeAsync" = some (.object 6))
  let (out,t) := promise s
  let (.normal entries,h) := Resources.beginDispose .async (.object i) t.world | none
  return (out,← discharge out {t with world := h} entries)

def branch (s : State) (b : Lane) : Option (Nat × State) := do
  let (p,t) ← resolved s
  let (q,u) ← (if b.delayed then thenDo t p .zero else some (p,t))
  thenDo u q (fun id => .push id b.label)

def schedule (m : Use) (left : Lane) (middle : Values.Text) (right : Lane) : Option State := do
  let (i,s) ← setup m
  let (a,s) ← branch s left
  let (closed,s) ← start i s
  let (b,s) ← thenDo s closed (fun id => .push id middle)
  let (c,s) ← branch s right
  let (all,s) := promise s
  let s ← subscribe s a (.collect all 0)
  let s ← subscribe s b (.collect all 1)
  let s ← subscribe s c (.collect all 2)
  subscribe s all .observe

def Use.wait : Use → Bool
  | .absent => false
  | _ => true

def left (m : Use) (a : Values.Text) : Lane := ⟨m.wait,a⟩

/-- Before the first job runs, three reactions are runnable. Even
the empty branch has not executed the user's then-handler inline. -/
theorem initially (m : Use) (a b c : Values.Text) :
    ∃ s, schedule m (left m a) b (left m c) = some s ∧
      s.jobs.queue.length = 3 ∧ s.sequence = [] ∧ s.executed = [] ∧ s.finished = none := by
  cases m <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.ResourceTurn
