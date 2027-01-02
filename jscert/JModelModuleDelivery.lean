import JModelModuleStep
import Test262ModuleImportReaction

/-!
In the single-promise client realm the host may settle before or after
registration. The state records the queue and the handled set for both
orders. A chained observer registers its own callback at the next fresh
index before resolving the second promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleDelivery
open Test262 Test262.ModuleImportReaction
open Flow (Plan System Runs)
open ModuleStep (Models changeState step)

variable {W Q R : Type} {sys : System (Engine × W) Q R}
  {q t : Engine} {w z : W} {late chain : Bool} {k : Handler} {o : Outcome}

def allocate : Plan (Engine × W) Q R Unit := changeState fun a => some a.alloc
def install (i : Nat) (h : Handler) : Plan (Engine × W) Q R Unit :=
  changeState fun a => a.subscribe i h
def settle (i : Nat) (v : Outcome) : Plan (Engine × W) Q R Unit :=
  changeState fun a => a.settle i v
def remove : Plan (Engine × W) Q R Unit := changeState fun a => some (pop a)

def schedule (late : Bool) (k : Handler) (o : Outcome) : Plan (Engine × W) Q R Unit :=
  allocate.bind fun _ =>
    if late then (settle 0 o).bind fun _ => install 0 k
    else (install 0 k).bind fun _ => settle 0 o

theorem schedule_iff :
    Runs sys (schedule late k o) ({},w) () (q,z) ↔ ModuleImportReaction.start late k o = some q ∧ w = z := by
  have reg : Models sys (install 0 k) (fun a => a.subscribe 0 k) := step
  have fire : Models sys (settle 0 o) (fun a => a.settle 0 o) := step
  have fresh : Models sys allocate (fun a => some a.alloc) := step
  cases late
  · exact Models.next fresh (Models.next reg fire)
  · exact Models.next fresh (Models.next fire reg)

def notify : Plan (Engine × W) Q R Unit :=
  .read fun st =>
    let idx := st.1.fresh
    allocate.bind fun _ => (install idx .report).bind fun _ =>
      remove.bind fun _ => settle idx normal

theorem notify_iff : Runs sys notify (q,w) () (t,z) ↔ report q = some t ∧ w = z := by
  have fresh : Models sys allocate (fun a => some a.alloc) := step
  have reg : Models sys (install q.fresh .report) (fun a => a.subscribe q.fresh .report) := step
  have consume : Models sys remove (fun a => some (pop a)) := step
  have fire : Models sys (settle q.fresh normal) (fun a => a.settle q.fresh normal) := step
  rw [notify,Runs.read_iff]
  exact Models.next fresh (Models.next reg (Models.next consume fire))

/-- Only a singleton queue can be discharged in this closed client. -/
def drain (k : Handler) (o : Outcome) : Plan (Engine × W) Q R Unit :=
  .read fun st => if st.1.queue = [(k,o)] then remove
    else .blocked "unexpected module reaction"

theorem drain_iff : Runs sys (drain k o) (q,w) () (t,z) ↔
    q.queue = [(k,o)] ∧ pop q = t ∧ w = z := by
  rw [drain,Runs.read_iff]
  change Runs sys (if q.queue = [(k,o)] then remove else _) _ _ _ ↔ _
  split
  · next h =>
      have consume : Models sys remove (fun a => some (pop a)) := step
      rw [consume]
      exact ⟨fun p => ⟨h,Option.some.inj p.1,p.2⟩,
        fun p => ⟨congrArg some p.2.1,p.2.2⟩⟩
  · next h =>
      constructor
      · intro run; cases run
      · intro p; exact False.elim (h p.1)

def Installed (sys : System (Engine × W) Q R) (w : W)
    (late : Bool) (k : Handler) (o : Outcome) (q : Engine) : Prop :=
  Runs sys (schedule late k o) ({},w) () (q,w) ∧
  q.fresh = 1 ∧ q.queue = [(k,o)] ∧ q.unhandled = [] ∧ q.lookup 0 = some (.settled o)

theorem installed_iff : Installed sys w late k o q ↔
    ModuleImportReaction.start late k o = some q ∧ Ready k o q := by
  constructor
  · rintro ⟨run,n,queue,ok,result⟩
    exact ⟨(schedule_iff.mp run).1,n,queue,ok,result⟩
  · rintro ⟨run,n,queue,ok,result⟩
    exact ⟨schedule_iff.mpr ⟨run,rfl⟩,n,queue,ok,result⟩

def Posted (sys : System (Engine × W) Q R) (w : W) (q t : Engine) : Prop :=
  Runs sys notify (q,w) () (t,w) ∧ t.lookup 1 = some (.settled normal) ∧
  t.unhandled = [] ∧ ∃ last, Runs sys (drain .report normal) (t,w) () (last,w) ∧ last.queue = []

theorem posted_iff : Posted sys w q t ↔ Reports q t := by
  constructor
  · rintro ⟨run,done,quiet,last,drained,empty⟩
    obtain ⟨atHead,rfl,_⟩ := drain_iff.mp drained
    exact ⟨(notify_iff.mp run).1,atHead,done,quiet,empty⟩
  · rintro ⟨run,queue,done,quiet,empty⟩
    exact ⟨notify_iff.mpr ⟨run,rfl⟩,done,quiet,_,drain_iff.mpr ⟨queue,rfl,rfl⟩,empty⟩

def Delivered (sys : System (Engine × W) Q R) (w : W) (o : Outcome) (late : Bool) :
    Bool → Prop
  | false => ∃ q t, Installed sys w late .resume o q ∧
      Runs sys (drain .resume o) (q,w) () (t,w) ∧ t.queue = []
  | true => ∃ q t, Installed sys w late .check o q ∧ Posted sys w q t

theorem delivered_iff : Delivered sys w o late chain ↔ Waits o late chain := by
  constructor
  · cases chain
    · rintro ⟨q,t,begins,drained,empty⟩
      obtain ⟨start,ready⟩ := installed_iff.mp begins
      obtain ⟨_,rfl,_⟩ := drain_iff.mp drained
      exact .direct start ready empty
    · rintro ⟨q,t,begins,done⟩
      obtain ⟨start,ready⟩ := installed_iff.mp begins
      exact .chain start ready (posted_iff.mp done)
  · intro h
    cases h with
    | direct start ready empty =>
      exact ⟨_,_,installed_iff.mpr ⟨start,ready⟩,drain_iff.mpr ⟨ready.scheduled,rfl,rfl⟩,empty⟩
    | chain start ready done =>
      exact ⟨_,_,installed_iff.mpr ⟨start,ready⟩,posted_iff.mpr done⟩

end JsProof.JSCert.Registered.ModuleDelivery
