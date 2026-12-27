import Test262AsyncClassAll

/-!
A separate Script profile for private async methods and generators.
The only top-level statements after construction launch Promise.all and
check its ordered results. No property helper or synchronous observer
is available in this realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncClassBare
open Values Classes AsyncClassAll
open AsyncElements (bindSome guardSome)

abbrev Tokens := AsyncClassAll.Input
structure File where
  kind : Flavor
  subject : PrivateGenerator.Subject
  requests : List Call
  expected : List Datum
  deriving Repr, DecidableEq, Lean.ToExpr

def File.program (f : File) : AsyncClassAll.Program :=
  ⟨f.kind,f.subject,.direct [],f.requests,f.expected⟩

def File.check (f : File) : Bool := f.program.check

def parse (input : Tokens) : Option File := do
  let (none,expr,ts) ← initial input.before | none
  let (kind,ms,tail) ← members {} 64 ts
  guard (ms.fields.isEmpty && ms.publicMethods.isEmpty)
  let rest ← if expr then Fields.statementEnd tail else some ((Fields.eat .semi tail).getD tail)
  let rest ← take [.word "var",.word "c",.assign,.word "new",.word "C",.lp,.rp,.semi,
    .word "Promise",.dot,.word "all",.lp,.lb] rest
  let gen := kind == .generator
  let reqs ← requests gen 24 rest
  guard (!reqs.isEmpty)
  let ts ← Fields.eat .lc (← PrivateGenerator.visible input.after)
  let (values,tail) ← comparisons gen 0 reqs ts
  close false tail
  return ⟨kind,⟨"C",expr,ms,"c"⟩,reqs,values⟩

/-- All previously visible public nodes, private slots and source
bindings survive. Allocation and changes to iterator state are allowed. -/
structure Frame (h next : Store) : Prop where
  publicNodes : ∀ i o, h.node i = some o → next.node i = some o
  slots : next.extra.slots = h.extra.slots
  classes : next.extra.classes = h.extra.classes
  locals : next.extra.locals = h.extra.locals

theorem Frame.refl (h : Store) : Frame h h :=
  ⟨fun _ _ ok => ok,rfl,rfl,rfl⟩

theorem Frame.trans {a b c : Store} (ab : Frame a b) (bc : Frame b c) : Frame a c :=
  ⟨fun i o ok => bc.publicNodes i o (ab.publicNodes i o ok),bc.slots.trans ab.slots,
   bc.classes.trans ab.classes,bc.locals.trans ab.locals⟩

theorem Frame.binding {a b : Store} (ok : Frame a b) (name : String) :
    bound b name = bound a name := by
  unfold bound
  rw [ok.classes,ok.locals]

theorem Frame.privateSlot {a b : Store} (ok : Frame a b) (addr : Address) :
    findSlot b addr = findSlot a addr := by
  unfold findSlot
  rw [ok.slots]

theorem issue_frame {kind req w arg after} (ok : Issued kind req w arg after) :
    Frame w.heap after := by
  obtain ⟨_,_,_,call⟩ := ok
  cases kind with
  | method =>
    obtain ⟨_,_,rfl⟩ := call
    exact .refl _
  | generator =>
    obtain ⟨capture,arr,args,it,suspended,_,_,made,created,_,rfl⟩ := call
    obtain ⟨_,extra,_,preserved⟩ := PrivateGenerator.materialized made
    cases created
    exact ⟨fun i o hit => Objects.Heap.allocate_preserves (preserved i o hit) {},
      congrArg (·.slots) extra,congrArg (·.classes) extra,congrArg (·.locals) extra⟩

theorem submitted_frame {kind table h s reqs ids last pending}
    (ok : Submitted kind table h s reqs ids last pending) : Frame h last := by
  induction ok with
  | done => exact .refl _
  | next call _ _ ih => exact (issue_frame call).trans ih

theorem begin_frame {kind table reqs h batch}
    (ok : begin kind table reqs h = some batch) : Frame h batch.heap := by
  obtain ⟨_,_,_,_,issued,_⟩ := begun ok
  exact submitted_frame issued

end JsProof.Test262.AsyncClassBare

/-!
The same invariant applies to all dynamic reactions, including the
interleaving with a detached observer. Suspending after a delegated
yield is allowed to change an iterator's continuation.
-/
namespace JsProof.Test262.AsyncClassBare
open Values Classes AsyncClassAll
open AsyncElements (bindSome guardSome)

private theorem forward {b after : Batch} {id v}
    (ok : b.forward id v = some after) : Frame b.heap after.heap := by
  unfold Batch.forward at ok
  obtain ⟨_,_,done⟩ := bindSome ok
  cases done
  exact .refl _

private theorem first {b after : Batch} {p target}
    (ok : b.first p target = some after) : Frame b.heap after.heap := by
  unfold Batch.first at ok
  obtain ⟨_,_,ok⟩ := bindSome ok
  obtain ⟨_,_,ok⟩ := bindSome ok
  obtain ⟨_,_,done⟩ := bindSome ok
  cases done
  exact .refl _

private theorem unwrap {b after : Batch} {p k x}
    (ok : b.unwrapped p k x = some after) : Frame b.heap after.heap := by
  unfold Batch.unwrapped at ok
  obtain ⟨_,_,done⟩ := bindSome ok
  cases done
  exact .refl _

private theorem yielded {b after : Batch} {p target}
    (ok : b.yielded p target = some after) : Frame b.heap after.heap := by
  unfold Batch.yielded at ok
  cases state : Generators.status b.heap p.iterator with
  | none => rw [state] at ok; cases ok
  | some it =>
    rw [state] at ok
    cases it with
    | executing =>
      obtain ⟨_,_,ok⟩ := bindSome ok
      obtain ⟨_,_,done⟩ := bindSome ok
      cases done
      exact ⟨fun _ _ hit => hit,rfl,rfl,rfl⟩
    | _ => cases ok

private theorem collect {b after : Batch} {i k r}
    (ok : b.collect i k r = some after) : Frame b.heap after.heap := by
  cases r with
  | rejected => cases ok
  | fulfilled v =>
    change (do b.commit i k (← b.observe v)) = some after at ok
    obtain ⟨_,_,ok⟩ := bindSome ok
    have same := (Batch.commit_frame ok).2.1
    rw [same]
    exact .refl _

private theorem compare {b after : Batch} {expected}
    (ok : b.compare expected = some after) : Frame b.heap after.heap := by
  unfold Batch.compare at ok
  obtain ⟨_,ok⟩ := guardSome ok
  obtain ⟨_,_,done⟩ := bindSome ok
  cases done
  exact .refl _

private theorem notify {b after : Batch} {nested result}
    (ok : b.notify nested result = some after) : Frame b.heap after.heap := by
  unfold Batch.notify at ok
  obtain ⟨_,ok⟩ := guardSome ok
  obtain ⟨_,_,done⟩ := bindSome ok
  cases done
  exact .refl _

theorem perform_frame {nested expected b task r after}
    (ok : perform nested expected b task r = some after) : Frame b.heap after.heap := by
  cases task with
  | privateReturn target | publicReturn target =>
    cases r with
    | rejected => cases ok
    | fulfilled v =>
      cases v with
      | scalar x => exact forward (id := target) (v := x) ok
      | _ => cases ok
  | argument p target =>
    cases r with
    | rejected => cases ok
    | fulfilled v =>
      cases v with
      | object id =>
        change (if id == p.input then b.first p target else none) = some after at ok
        split at ok
        · exact first ok
        · cases ok
      | _ => cases ok
  | unwrap p target =>
    cases r with
    | rejected => cases ok
    | fulfilled v =>
      cases v with
      | scalar x => exact unwrap (p := p) (k := target) (x := x) ok
      | _ => cases ok
  | delegate p target =>
    cases r with
    | rejected => cases ok
    | fulfilled v =>
      cases v with
      | object id =>
        change (if id == p.inner then b.yielded p target else none) = some after at ok
        split at ok
        · exact yielded ok
        · cases ok
      | _ => cases ok
  | resolveElement i k => exact collect (i := i) (k := k) (r := r) ok
  | compare =>
    cases r with
    | rejected => cases ok
    | fulfilled v =>
      cases v with
      | object id =>
        match id with
        | 0 | 1 | 2 | Nat.succ (Nat.succ (Nat.succ (Nat.succ _))) => cases ok
        | 3 => exact compare (expected := expected) ok
      | _ => cases ok
  | notify =>
    cases r with
    | fulfilled v =>
      cases v with
      | scalar x =>
        cases x with
        | undef => exact notify (nested := nested) (result := true) ok
        | _ => cases ok
      | _ => cases ok
    | rejected v =>
      cases v with
      | testError id =>
        cases id with
        | zero => exact notify (nested := nested) (result := false) ok
        | succ => cases ok
      | _ => cases ok
  | outer => cases ok

private theorem resume_frame {b outer label r next}
    (ok : resume b outer label r = some next) : Frame b.heap next.active.heap := by
  unfold resume at ok
  obtain ⟨q,_,ok⟩ := bindSome ok
  cases hs : q.ledger.queue with
  | nil => rw [hs] at ok; cases ok
  | cons j tail =>
    cases tail with
    | cons => rw [hs] at ok; cases j; cases ok
    | nil =>
      rw [hs] at ok
      cases j
      obtain ⟨_,ok⟩ := guardSome ok
      obtain ⟨_,_,done⟩ := bindSome ok
      have same := (attached done).2.1
      rw [same]
      exact .refl _

theorem service_frame {expected m task r next}
    (ok : service expected m task r = some next) :
    Frame m.active.heap next.active.heap := by
  have inner (task : Work)
      (done : (do
        let b ← perform m.outside.isSome expected m.active task r
        return {m with active := b}) = some next) :
      Frame m.active.heap next.active.heap := by
    obtain ⟨_,ran,done⟩ := bindSome done
    cases done
    exact perform_frame ran
  cases task with
  | outer label => exact resume_frame (outer := m.outside) (label := label) (r := r) ok
  | privateReturn k => exact inner (.privateReturn k) ok
  | publicReturn k => exact inner (.publicReturn k) ok
  | argument p k => exact inner (.argument p k) ok
  | unwrap p k => exact inner (.unwrap p k) ok
  | delegate p k => exact inner (.delegate p k) ok
  | resolveElement i k => exact inner (.resolveElement i k) ok
  | compare => exact inner .compare ok
  | notify => exact inner .notify ok

theorem runs_frame {expected first jobs last} (ran : Runs expected first jobs last) :
    Frame first.active.heap last.active.heap := by
  induction ran with
  | done => exact .refl _
  | next step _ ih =>
    obtain ⟨_,_,_,_,_,serviceOk⟩ := advance_fifo step
    exact (service_frame serviceOk).trans ih

end JsProof.Test262.AsyncClassBare

/-!
All asynchronous aggregation steps preserve the class store visible
just before the argument expressions are evaluated. Earlier synchronous
observations may have intentionally changed descriptors.
-/
namespace JsProof.Test262.AsyncClassBare
open Values Classes AsyncClassAll
open Classes.PrivateGenerator (World)

def Prepared (p : AsyncClassAll.Program) (w : World) (h : Store) : Prop :=
  match p.observer with
  | .direct checks => ∃ events, Fields.Completes [] w.heap checks events h
  | .nested e expected =>
    ∃ seen restored r,
      WithProperties.Completes (applyCode 12) w.heap e.setup.tail seen ∧
      e.Recovered seen restored ∧ e.Entered (applyCode 12) restored r ∧
      r.value = expected ∧ h = r.whenReady

theorem started_frame {p : AsyncClassAll.Program} {w first} (ok : p.Started w first) :
    ∃ h, Prepared p w h ∧ Frame h first.active.heap := by
  unfold AsyncClassAll.Program.Started at ok
  unfold Prepared
  cases side : p.observer <;> rw [side] at ok
  case direct checks =>
    obtain ⟨events,h,seen,submitted,_⟩ := ok
    exact ⟨h,⟨events,seen⟩,begin_frame submitted⟩
  case nested e expected =>
    obtain ⟨seen,restored,r,b,q,ready,recovered,entered,value,submitted,_,_,sent⟩ := ok
    have unchanged := (attached sent).2.1
    refine ⟨r.whenReady,⟨seen,restored,r,ready,recovered,entered,value,rfl⟩,?_⟩
    rw [unchanged]
    exact begin_frame submitted

theorem execution_frame {p : AsyncClassAll.Program} {last} (ran : p.Execution last) :
    ∃ w h, Ready p.kind p.subject w ∧ Prepared p w h ∧ Frame h last.active.heap := by
  obtain ⟨w,first,made,initialized,jobs⟩ := ran
  obtain ⟨h,prepared,frame⟩ := started_frame (AsyncClassAll.Program.started initialized)
  exact ⟨w,h,ready made,prepared,frame.trans (runs_frame jobs)⟩

theorem aggregate_frame {strict : Bool} {effective : String}
    (ok : AsyncClassAll.Pass strict effective) :
    ∃ ts p last w h, LexedWith AsyncClassAll.lexAll strict effective ts ∧
      AsyncClassAll.parse ts = some p ∧ p.Success last ∧
      Ready p.kind p.subject w ∧ Prepared p w h ∧ Frame h last.active.heap := by
  obtain ⟨ts,p,last,tokens,parsed,done⟩ := ok
  obtain ⟨w,h,frame⟩ := execution_frame done.1
  exact ⟨ts,p,last,w,h,tokens,parsed,done,frame⟩

theorem File.frame {f : File} {last} (ran : f.program.Execution last) :
    ∃ w, Ready f.kind f.subject w ∧ Frame w.heap last.active.heap := by
  obtain ⟨w,h,ready,prepared,frame⟩ := execution_frame ran
  change ∃ events, Fields.Completes [] w.heap [] events h at prepared
  obtain ⟨events,done⟩ := prepared
  cases done
  exact ⟨w,ready,frame⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts f last, LexedWith AsyncClassAll.lexAll strict effective ts ∧ parse ts = some f ∧ f.program.Success last

theorem pass {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncClassAll.lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check = true)
    (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨last,done⟩ := f.program.check_iff.mp ok
  exact ⟨ts,f,last,lexedWith AsyncClassAll.lexAll bind comment tokens strict,parsed,done⟩

theorem Pass.checked {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts f, LexedWith AsyncClassAll.lexAll strict effective ts ∧ parse ts = some f ∧ f.check = true := by
  obtain ⟨ts,f,last,lex,parsed,done⟩ := ok
  exact ⟨ts,f,lex,parsed,f.program.check_iff.mpr ⟨last,done⟩⟩

theorem Pass.completed {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts f last w,
      LexedWith AsyncClassAll.lexAll strict effective ts ∧ parse ts = some f ∧ f.program.Success last ∧
      Ready f.kind f.subject w ∧ Frame w.heap last.active.heap ∧
      last.active.slots = f.expected.map some ∧ last.active.reported = some true ∧
      last.active.ledger.queue = [] ∧ last.active.ledger.unhandled = [] := by
  obtain ⟨ts,f,last,lex,parsed,done⟩ := ok
  obtain ⟨w,initial,frame⟩ := File.frame (f := f) done.1
  obtain ⟨_,_,_,_,_,ordered⟩ := done.post
  exact ⟨ts,f,last,w,lex,parsed,done,initial,frame,ordered⟩

end JsProof.Test262.AsyncClassBare
