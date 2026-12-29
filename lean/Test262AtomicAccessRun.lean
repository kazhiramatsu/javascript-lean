import Test262AtomicAccessHarness

/-!
Assertions are expanded in the order of the pinned helper loops. Each failed validation is proved to stop for arbitrary subsequent conversions and data operations. A compact repetition count is valid because every trial preserves the external state. The single typeof assertion, when present, assumes the standard intrinsic Atomics.waitAsync.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAccess
open JsProof.Objects.TypedArrays (Element Witness Fixed)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)

def correctSlot (s : Slot) (a : Arg) : Bool :=
  match a with
  | .poisoned p => decide (s = p)
  | .generated => decide (s = .index)
  | _ => true

def placed : List Slot → List Arg → Bool
  | [],[] => true
  | s :: ss,a :: as => correctSlot s a && placed ss as
  | _,_ => false

theorem placed_arity (ok : placed slots args = true) : slots.length = args.length := by
  induction slots generalizing args with
  | nil => cases args <;> first | rfl | cases ok
  | cons s ss ih =>
    cases args with
    | nil => cases ok
    | cons a as => exact congrArg Nat.succ (ih (Bool.and_eq_true _ _ |>.mp ok).2)

def Arg.poison : Arg → Bool
  | .poisoned _ => true
  | _ => false

def Arg.literal : Arg → Bool
  | .number _ | .bigint _ => true
  | _ => false

def payload (f : Family) (args : List Arg) : Bool :=
  match f,args with
  | .range,.generated :: more => more.all Arg.literal
  | .nonView,_ => args.all Arg.literal
  | .poison,_ =>
    (args.filter Arg.poison).length == 1 && args.all fun a => a.literal || a.poison
  | _,_ => false

def Program.ready (p : Program) :=
  placed p.op.slots p.args && payload p.roster.family p.args &&
  (p.typeCheck == decide (p.op = .waitAsync))

def Trial.allowed (q : Trial) (op : Op) : Bool :=
  q.receiver.allocates &&
    match q.edge,validate op q.receiver.target with
    | none,none => true
    | some _,some c => decide (c.count = 2 ∨ c.count = 4 ∨ c.count = 8)
    | _,_ => false

inductive CheckedTrial (q : Trial) (op : Op) : Prop where
  | early : q.receiver.allocates = true → q.edge = none →
      validate op q.receiver.target = none → CheckedTrial q op
  | range {c b} : q.receiver.allocates = true → q.edge = some b →
      validate op q.receiver.target = some c →
      (c.count = 2 ∨ c.count = 4 ∨ c.count = 8) → CheckedTrial q op

theorem allowed_iff : Trial.allowed q op = true ↔ CheckedTrial q op := by
  rw [Trial.allowed,Bool.and_eq_true]
  constructor
  · rintro ⟨allocated,ok⟩
    cases e : q.edge <;> cases v : validate op q.receiver.target <;>
      rw [e,v] at ok
    · exact .early allocated e v
    · cases ok
    · cases ok
    · exact .range allocated e v (of_decide_eq_true ok)
  · intro ok
    cases ok with
    | early a e v => rw [e,v]; exact ⟨a,rfl⟩
    | range a e v count => rw [e,v]; exact ⟨a,decide_eq_true count⟩

def Trial.fault (q : Trial) : Fault :=
  if q.edge.isSome then .rangeError else .typeError

def Trial.hooks (q : Trial) : List Hook :=
  match q.edge with | none => [] | some e => e.hooks

/-- An allocated IdxGen object is created as the argument list is built.
Its valueOf or toString executes only when ToIndex runs. -/
def Trial.request (q : Trial) (seed : Request S)
    (record : List Hook → S → S) : Option (Request S) :=
  match q.edge with
  | none => some seed
  | some e => do
    let w ← q.receiver.target.slots
    let n ← w.length
    let result ← (e.make n).bind convert
    pure (result.request record)

theorem CheckedTrial.stops (ok : CheckedTrial q op) (seed : Request S)
    (record : List Hook → S → S) (empty : ∀ s, record [] s = s) :
    ∃ req, q.request seed record = some req ∧
      ∀ (resume : Location → S → Except Fault A × S) s,
        invoke op q.receiver.target req resume s =
          (.error q.fault,record q.hooks s) := by
  cases ok with
  | early _ e v =>
    refine ⟨seed,by rw [Trial.request,e],?_⟩
    intro resume s
    rw [Trial.fault,Trial.hooks,e]
    change invoke op q.receiver.target seed resume s = (.error .typeError,record [] s)
    rw [empty]
    exact stopped (before_index v seed s) resume
  | @range c b _ e v count =>
    obtain ⟨slots,len,_,_⟩ := checked_iff.mp v
    refine ⟨(b.expected c.count).request record,?_,?_⟩
    · rw [Trial.request,e]
      exact repack slots (repack len (repack (Edge.generated b count) rfl))
    · intro resume s
      rw [Trial.fault,Trial.hooks,e]
      exact stopped (b.fails v record s) resume

structure Report where
  probes : Nat
  finished : Bool
  deriving Lean.ToExpr, DecidableEq, Repr

def run (_strict : Bool) (p : Program) : Option Report :=
  if p.ready && p.roster.trials.all (fun q => q.allowed p.op) then some ⟨p.probes,true⟩ else none

structure Runs (_strict : Bool) (p : Program) (last : Report) : Prop where
  ready : p.ready = true
  each : ∀ q ∈ p.roster.trials, CheckedTrial q p.op
  finished : last = ⟨p.probes,true⟩

theorem traversal (xs : List Trial) : xs.all (fun q => q.allowed op) = true ↔
    ∀ q ∈ xs, CheckedTrial q op := by
  induction xs with
  | nil =>
    constructor
    · intro _ q mem
      cases mem
    · intro _
      rfl
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true]
    constructor
    · rintro ⟨one,tail⟩ q mem
      cases mem with
      | head => exact allowed_iff.mp one
      | tail _ rest => exact ih.mp tail q rest
    · intro all
      exact ⟨allowed_iff.mpr (all x (.head _)), ih.mpr (fun q mem => all q (.tail x mem))⟩

theorem run_iff : run strict p = some last ↔ Runs strict p last := by
  rw [run]
  constructor
  · intro eq
    split at eq
    next both =>
      obtain ⟨ready,all⟩ := (Bool.and_eq_true _ _).mp both
      refine ⟨ready,?_,(Option.some.inj eq).symm⟩
      intro q mem
      exact (traversal _).mp all q mem
    · cases eq
  · intro ok
    have all : p.roster.trials.all (fun q => q.allowed p.op) = true :=
      (traversal _).mpr ok.each
    rw [ok.ready,all,ok.finished]
    rfl

theorem Runs.unique (a : Runs strict p x) (b : Runs strict p y) : x = y :=
  a.finished.trans b.finished.symm

theorem Runs.complete (ok : Runs strict p last) :
    p.op.slots.length = p.args.length ∧ last.probes = p.probes ∧ last.finished = true := by
  obtain ⟨a,_⟩ := (Bool.and_eq_true _ _).mp ok.ready
  exact ⟨placed_arity ((Bool.and_eq_true _ _).mp a).1,
    congrArg Report.probes ok.finished,congrArg Report.finished ok.finished⟩

def recordHooks (hs : List Hook) (s : List Hook × S) : List Hook × S := (s.1 ++ hs,s.2)

/-- State includes a history of user-defined coercion hooks and an
arbitrary payload. This applies independently to every repetition of
the callback, including the seven excluded-passthrough variants. -/
theorem Runs.isolated (ok : Runs strict p last) (member : q ∈ p.roster.trials)
    (seed : Request (List Hook × S)) :
    ∃ req, q.request seed recordHooks = some req ∧
      ∀ (resume : Location → List Hook × S → Except Fault A × List Hook × S) hs h,
        invoke p.op q.receiver.target req resume (hs,h) =
          (.error q.fault,hs ++ q.hooks,h) := by
  have empty (s : List Hook × S) : recordHooks [] s = s := by
    rw [recordHooks,List.append_nil]
  obtain ⟨req,built,halt⟩ := (ok.each q member).stops (A:=A) seed recordHooks empty
  exact ⟨req,built,fun resume hs h => halt resume (hs,h)⟩

end JsProof.Test262.AtomicAccess
