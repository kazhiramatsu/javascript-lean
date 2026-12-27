import Test262AsyncEvalDefaultInvoke

/-!
The synchronous client calls assert.throws and checks callCount only on success. The asynchronous client compares the same-realm rejection constructor, observes the counter in the next reaction and attaches both terminal callbacks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncEvalDefault
inductive Task where
  | watch | counter | report
  deriving DecidableEq

inductive Probe where
  | throws (ok : Bool)
  | errorClass (ok : Bool)
  | count (ok : Bool)
  deriving DecidableEq

structure State where
  probes : List Probe := []
  reports : List Async.Value := []
  path : List Task := []
  deriving DecidableEq

abbrev Job := Async.Job Task
abbrev Ops := List (AsyncEdge.Op Task)
abbrev Batch := Option (State × Ops)
abbrev Driver := AsyncEdge.Driver Task State
abbrev World := AsyncEdge.World Task State

def undef : Async.Value := .scalar .undef
def ok : Async.Outcome := .fulfilled undef
def syntaxObject : Async.Value := .object 0
def failure (id : Nat) : Async.Outcome := .rejected (.testError id)

def launch (c : Client) : Batch :=
  if c.promise then
    let pending := if c.syntaxFailure then Async.Outcome.rejected syntaxObject else ok
    some ({},[.alloc,.settle 0 pending,.alloc,.on 0 .watch,.alloc,
      .on 1 .counter,.alloc,.on 2 .report])
  else
    let probes := if c.syntaxFailure && c.constructorOK then [.throws true,.count c.countOK]
      else [.throws false]
    some ({probes := probes},[])

/-- The second rejection callback invokes $DONE with the assertion
error and returns normally. The third callback then also invokes $DONE.
A host that looked only at its final call could miss the failure. -/
def dispatch (c : Client) (s : State) : Job → Batch
  | (.watch,.fulfilled _) => some (s,[.settle 1 (failure 0)])
  | (.watch,.rejected (.object 0)) =>
    some ({s with probes := s.probes ++ [.errorClass c.constructorOK]},
      [.settle 1 (if c.constructorOK then ok else failure 1)])
  | (.counter,.fulfilled _) =>
    some ({s with probes := s.probes ++ [.count c.countOK]},
      [.settle 2 (if c.countOK then ok else failure 2)])
  | (.counter,.rejected e) => some ({s with reports := s.reports ++ [e]},[.settle 2 ok])
  | (.report,.fulfilled v) | (.report,.rejected v) =>
    some ({s with reports := s.reports ++ [v]},[.settle 3 ok])
  | _ => none

def handle (c : Client) (_fresh : Nat) (s : State) (j : Job) : Batch := do
  let (st,ops) ← dispatch c s j
  return ({st with path := s.path ++ [j.1]},ops)

def success (promise : Bool) : State :=
  if promise then
    ⟨[.errorClass true,.count true],[undef],[.watch,.counter,.report]⟩
  else ⟨[.throws true,.count true],[],[]⟩

def driver (c : Client) : Driver := ⟨launch c,handle c,fun s => decide (s = success c.promise)⟩

def jobs (promise : Bool) : Nat := if promise then 3 else 0

def finalData : Client → State
  | ⟨false,true,true,b⟩ => ⟨[.throws true,.count b],[],[]⟩
  | ⟨false,_,_,_⟩ => ⟨[.throws false],[],[]⟩
  | ⟨true,false,_,_⟩ =>
    ⟨[],[.testError 0,undef],[.watch,.counter,.report]⟩
  | ⟨true,true,false,_⟩ =>
    ⟨[.errorClass false],[.testError 1,undef],[.watch,.counter,.report]⟩
  | ⟨true,true,true,b⟩ =>
    ⟨[.errorClass true,.count b],[if b then undef else .testError 2],[.watch,.counter,.report]⟩

theorem total (c : Client) : AsyncEdge.Total (driver c) (jobs c.promise) (finalData c) := by
  obtain ⟨promise,hit,ctor,count⟩ := c
  cases promise with
  | false =>
    cases hit <;> cases ctor <;> exact ⟨_,rfl,.idle rfl rfl⟩
  | true =>
    cases hit <;> cases ctor <;> cases count <;>
      exact ⟨_,rfl,.next rfl rfl (.next rfl rfl (.next rfl rfl (.idle rfl rfl)))⟩

theorem accepted_iff (c : Client) : (driver c).accept (finalData c) = true ↔ c.Correct := by
  obtain ⟨promise,hit,ctor,count⟩ := c
  cases promise <;> cases hit <;> cases ctor <;> cases count <;>
    unfold Client.Correct <;> decide

theorem passes_iff (c : Client) : (driver c).Passes ↔ c.Correct :=
  (total c).passes_iff.trans (accepted_iff c)

theorem checked_iff (c : Client) : (driver c).check (jobs c.promise) = true ↔ (driver c).Passes :=
  (total c).check_iff.trans (total c).passes_iff.symm

end JsProof.Test262.AsyncEvalDefault
