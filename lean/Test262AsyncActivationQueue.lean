import Test262AsyncActivationInvoke
import Test262ObjectValues

/-!
Settle the returned promise before subscription. The actual reaction
receives either its original fulfillment value or its rejection reason.
The terminal callback returns undefined in all admitted cases. Unhandled
rejections remain in the task table and invalidate the driver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncActivation
inductive Task where
  | direct | helper | expectRejection
  deriving DecidableEq

structure State where
  checks : List Bool
  reports : List (List Async.Value) := []
  deriving DecidableEq

abbrev Job := Async.Job Task
abbrev Batch := Option (State × List (AsyncEdge.Op Task))
abbrev Driver := AsyncEdge.Driver Task State
abbrev World := AsyncEdge.World Task State

def undef : Async.Value := .scalar .undef
def typeError : Async.Value := .object 5
def message : Async.Value := .scalar (.text (GeneratorMeta.ascii "promise should be rejected"))
def normal : Async.Outcome := .fulfilled undef
def assertionFailed (n : Nat) : Async.Outcome := .rejected (.testError n)
def throwOrFallthrough (failed : Bool) : Async.Outcome :=
  if failed then .rejected typeError else normal

def Client.returned : Client → Async.Outcome
  | .instanceCheck _ => normal
  | .rejection abrupt | .orphan _ abrupt => throwOrFallthrough abrupt
  | .forwarded pass | .helper pass => if pass then normal else assertionFailed 0
  | .arguments first second =>
    if first then if second = some true then normal else assertionFailed 1
    else assertionFailed 0

def Client.probes : Client → List Bool
  | .instanceCheck ok | .forwarded ok | .helper ok | .orphan ok _ => [ok]
  | .arguments first second => if first then [true] ++ second.toList else [false]
  | .rejection _ => []

def Client.handler : Client → Option Task
  | .instanceCheck _ | .orphan .. => none
  | .helper _ => some .helper
  | .rejection _ => some .expectRejection
  | _ => some .direct

def Client.subscription (c : Client) : List (AsyncEdge.Op Task) :=
  match c.handler with
  | none => []
  | some k => [.alloc,.on 0 k]

def start (c : Client) : Batch :=
  some (⟨c.probes,[]⟩,[.alloc,.settle 0 c.returned] ++ c.subscription)

/-- $DONE as handler receives one argument even on fulfillment with
undefined. The helper wraps it and calls it with *no* arguments.
The rejection-expecting function deliberately accepts any rejection. -/
def callback : Job → List Async.Value
  | (.direct,.fulfilled x) | (.direct,.rejected x) | (.helper,.rejected x) => [x]
  | (.helper,.fulfilled _) | (.expectRejection,.rejected _) => []
  | (.expectRejection,.fulfilled _) => [message]

def handle (_ : Nat) (s : State) (j : Job) : Batch :=
  some ({s with reports := s.reports ++ [callback j]},[.settle 1 normal])

def Client.goal : Client → State
  | .instanceCheck _ | .orphan .. => ⟨[true],[]⟩
  | .helper _ => ⟨[true],[[]]⟩
  | .forwarded _ => ⟨[true],[[undef]]⟩
  | .arguments .. => ⟨[true,true],[[undef]]⟩
  | .rejection _ => ⟨[],[[]]⟩

def driver (c : Client) : Driver :=
  ⟨start c, handle, fun s => decide (s = c.goal)⟩

def Client.jobs (c : Client) : List Job :=
  c.handler.toList.map fun k => (k,c.returned)

def Client.exit (c : Client) : State :=
  ⟨c.probes,c.jobs.map callback⟩

def Client.unhandled (c : Client) : List Nat :=
  if c.returned.isRejection && c.handler.isNone then [0] else []

def Client.Valid (c : Client) : Prop :=
  c.exit = c.goal ∧ c.unhandled = []

structure Complete (c : Client) (s t : World) : Prop where
  launch : (driver c).launch = some s
  initial : s.data = ⟨c.probes,[]⟩
  pending : s.tasks.queue = c.jobs
  returned : s.tasks.lookup 0 = some (.settled c.returned)
  jobs : Reactions.Runs (driver c).engine s c.jobs t
  retained : t.tasks.lookup 0 = some (.settled c.returned)
  chained : t.tasks.lookup 1 =
    (match c.handler with | none => none | some _ => some (.settled normal))
  finalData : t.data = c.exit
  pendingErrors : t.tasks.unhandled = c.unhandled

theorem complete (c : Client) : ∃ s t, Complete c s t := by
  cases c with
  | instanceCheck seen =>
    cases seen <;> exact ⟨_,_,rfl,rfl,rfl,rfl,.idle rfl,rfl,rfl,rfl,rfl⟩
  | orphan called failed =>
    cases called <;> cases failed <;> exact ⟨_,_,rfl,rfl,rfl,rfl,.idle rfl,rfl,rfl,rfl,rfl⟩
  | arguments first second =>
    cases first <;> cases second with
    | none => exact ⟨_,_,rfl,rfl,rfl,rfl,.next rfl rfl (.idle rfl),rfl,rfl,rfl,rfl⟩
    | some last =>
      cases last <;> exact ⟨_,_,rfl,rfl,rfl,rfl,.next rfl rfl (.idle rfl),rfl,rfl,rfl,rfl⟩
  | forwarded flag | helper flag | rejection flag =>
    cases flag <;> exact ⟨_,_,rfl,rfl,rfl,rfl,.next rfl rfl (.idle rfl),rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncActivation
