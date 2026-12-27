import Test262DynamicOptionLaunch

/-!
All synchronous imports reject before their handlers are attached. Their callbacks run in FIFO order. Promise.all records each successful callback value at its source index. The final callback reports exactly once. Only the constructor or identity check is specialized here. Promise.all uses the existing receive operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Fault
open AsyncGeneratorBrand (Site Actor Job Ops child array receive passed terminal answer)
open Objects.Assign (bind_some_iff)

structure State where
  data : Actor
  jobs : List Job := []
  deriving Repr

abbrev World := AsyncEdge.World Site State

def Program.observe (p : Program) (i : Nat) (r : Async.Outcome) : Async.Outcome :=
  if Fault.probe p.probe i r then Async.unitResult else .rejected (.testError (i+1))

def Program.react (p : Program) (s : Actor) : Job → Option (Actor × Ops)
  | (.inspect i .type,r) => some (s,[.settle (child i) (p.observe i r)])
  | (.inspect ..,_) => none
  | (.collect i,r) => receive p.calls.length i s r
  | (.pass,r) => some (s,[.settle (passed p.calls.length) (answer r)])
  | (.done,r) =>
    let last := if p.probe = .identity then 2 else terminal p.calls.length
    some ({s with reports := s.reports ++ [AsyncGeneratorBrand.value r]},
      [.settle last Async.unitResult])

def Program.next (p : Program) (_ : Nat) (s : State) (j : Job) : Option (State × Ops) := do
  let (a,ops) ← p.react s.data j
  return (⟨a,s.jobs ++ [j]⟩,ops)

def inspections (mode : Probe) : Nat → List Call → List Job
  | _,[] => []
  | i,_ :: cs => (.inspect i .type,mode.expected i) :: inspections mode (i+1) cs

def collected : Nat → List Call → List Job
  | _,[] => []
  | i,_ :: cs => (.collect i,Async.unitResult) :: collected (i+1) cs

def values : Nat → List Call → List (Nat × Async.Value)
  | _,[] => []
  | i,_ :: cs => (i,Async.undef) :: values (i+1) cs

def Program.jobs (p : Program) :=
  let early := inspections p.probe 0 p.calls
  let done : Job := (.done,Async.unitResult)
  match p.probe with
  | .identity => early ++ [done]
  | .constructor => early ++ (collected 0 p.calls ++ [(Site.pass,array p.calls.length),done])

def Program.entries (p : Program) :=
  if p.probe = .constructor then values 0 p.calls else []

def Program.accept (p : Program) (s : State) :=
  decide (s.jobs = p.jobs) && decide (s.data.reports = [Async.undef]) &&
    decide (s.data.remaining = 0) && decide (s.data.values = p.entries)

def Program.first (p : Program) : State :=
  ⟨{remaining := if p.probe = .constructor then p.calls.length else 0},[]⟩

def Program.driver (p : Program) : AsyncEdge.Driver Site State :=
  ⟨p.commands.map (fun ops => (p.first,ops)),p.next,p.accept⟩

theorem Program.checked_error (p : Program) (i : Nat) (reason : Reason) :
    p.observe i (rejection i reason) = Async.unitResult ↔ rejection i reason = p.probe.expected i := by
  rw [← probe_correct,Program.observe]
  cases h : Fault.probe p.probe i (rejection i reason) with
  | true => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | false => exact ⟨fun h => (by cases h),fun h => (by cases h)⟩

theorem Program.origin {p : Program} {data ops}
    (h : p.driver.start = some (data,ops)) :
    data = p.first ∧ ∃ failures, Issued p.calls failures ∧
      ops = launch 0 failures ++ p.suffix := by
  obtain ⟨_,got,h⟩ := Objects.Assign.map_some h
  cases h
  exact ⟨rfl,Program.dispatched got⟩

theorem history {p : Program} {s t : World} {js : List Job}
    (h : AsyncEdge.Execution p.driver s js t) : t.data.jobs = js := by
  have result := h.post (fun _ => True) State.jobs (fun j => j)
    (by
      intro data ops start
      rw [(Program.origin start).1]
      exact ⟨True.intro,rfl⟩)
    (by
      intro n x j _ _ step _
      change p.next n x j = _ at step
      unfold Program.next at step
      obtain ⟨⟨_,_⟩,_,step⟩ := bind_some_iff.mp step
      cases step
      exact ⟨True.intro,rfl⟩)
  have unchanged : ∀ xs : List Job, xs.map (fun j => j) = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons x) ih
  exact result.2.trans (unchanged js)

end JsProof.Test262.DynamicOption.Fault
