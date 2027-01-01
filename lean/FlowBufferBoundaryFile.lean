import FlowBufferBoundaryResize

/-!
Distinguish a resize, checked for both resource outcomes, from
an attempted evaluation of an unbound identifier. The latter's
method availability is a realm assumption. There is no call to grow.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferBoundaryComposition
open Values Objects Objects.Buffers Objects.Buffers.Attempt Flow.Linear Flow.Linear.Sample
open BufferBoundary LinearSweep
open BufferAttemptComposition (attemptPlan attempt_eq)
variable {p : BufferBoundary.Program} {strict resources : Bool} {b : Init}
  {n : Option Nat} {e : Nat} {r : BufferBoundary.Result} {pair : BufferBoundary.Pair}


def admit (b : Init) (n : Option Nat) (e : Nat) : Code Unit Unit :=
  Flow.Linear.require (b.ready = true) <|
  (isolate (BufferAttempt.methodHeap .resize)
    (BufferAttemptComposition.resolve .resize)).bind fun
    | (.normal (.object 1),_) =>
      (attemptPlan .resize (some b.slots) (input n)).bind fun report =>
        Flow.Linear.require (report = ⟨.ready (len n),some b.slots,[]⟩) <|
        Flow.Linear.require (len n ≤ b.max ∧ e = len n) (.done ())
    | _ => .blocked "missing resize method"

theorem admit_iff : Seen (admit b n e) () ↔ resizeGate b n e = true := by
  have read := BufferAttemptComposition.resolved .resize
  rw [admit,required,composed,resizeGate,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    admitted,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨ready,⟨status,h⟩,get,next⟩
    have eq := Option.some.inj ((trace_iff.mp (isolate_trace.mp get).1).symm.trans (trace_iff.mp read))
    cases eq
    obtain ⟨report,attempted,final⟩ := composed.mp next
    obtain ⟨rfl,rest⟩ := required.mp final
    rw [Seen,Query.trace,attempt_eq] at attempted
    exact ⟨⟨⟨ready,(BufferAttempt.intrinsic .resize).2.2.1⟩,attempted⟩,(required.mp rest).1⟩
  · rintro ⟨⟨⟨ready,_⟩,attempted⟩,size⟩
    refine ⟨ready,(_, _),isolate_trace.mpr ⟨read,rfl⟩,composed.mpr
      ⟨⟨.ready (len n),some b.slots,[]⟩,?_,required.mpr ⟨rfl,required.mpr ⟨size,done.mpr rfl⟩⟩⟩⟩
    rw [Seen,Query.trace,attempt_eq];exact attempted

def program (s : Bool) : BufferBoundary.Program → Code Unit BufferBoundary.Pair
  | .resize b n e =>
    (admit b n e).bind fun _ =>
    (trial b n e false).bind fun left =>
    (trial b n e true).bind fun right => .done (.resize left right)
  | .unbound b n =>
    Flow.Linear.require (skipGate b = true) <|
    (dispatch s "ab" b.length b.max n).bind fun result =>
    (checkResult s).bind fun _ => .done (.skipped result)

theorem program_iff :
    Seen (program strict p) pair ↔ BufferBoundary.Runs strict p pair := by
  cases p with
  | resize b n e =>
    rw [program,followed,admit_iff,composed]
    constructor
    · rintro ⟨gate,a,left,last⟩
      obtain ⟨c,right,finish⟩ := composed.mp last
      rw [done.mp finish]
      exact .resize gate (trial_iff.mp left) (trial_iff.mp right)
    · intro ok
      cases ok with
      | resize g a c =>
        exact ⟨g,_,trial_iff.mpr a,composed.mpr ⟨_,trial_iff.mpr c,done.mpr rfl⟩⟩
  | unbound b n =>
    rw [program,required,composed]
    constructor
    · rintro ⟨gate,response,first,last⟩
      rw [done.mp (followed.mp last).2,no_call.mp first]
      exact .skipped gate (missing strict).2.2.2.1 (declared strict).2.2 (no_invocation ..)
    · intro ok
      cases ok with
      | skipped gate _ _ _ =>
        exact ⟨gate,_,no_call.mpr rfl,followed.mpr ⟨checkedResult _,done.mpr rfl⟩⟩

theorem skipped {size : Nat} (ok : Seen (program strict (.unbound b size)) pair) :
    pair = .skipped ⟨.missing,0,b.length⟩ ∧
      ∀ v, Seen (dispatch strict "sab" b.length b.max size) v → v.calls = 1 :=
  ⟨(program_iff.mp ok).did_not_call.1,fun _ => real_call⟩

def File (s : Bool) (p : BufferBoundary.Program) := ∃ last, Seen (program s p) last

theorem file_iff : File strict p ↔ ∃ last, BufferBoundary.Runs strict p last := by
  exact exists_congr fun _ => program_iff

theorem check_iff : BufferBoundary.check p = true ↔ ∀ s, File s p := by
  rw [BufferBoundary.check_iff]
  exact ⟨fun all s => file_iff.mpr (all s),fun all s => file_iff.mp (all s)⟩

def Verified (unresolved s : Bool) (src : String) :=
  ∃ ts p, LexedWith BufferBoundary.lex s src ts ∧ BufferBoundary.parse ts = some p ∧
    File s p ∧ p.unresolved = unresolved

theorem verified_iff {unresolved : Bool} {src : String} :
    Verified unresolved strict src ↔ BufferBoundary.Verified unresolved strict src := by
  constructor
  · rintro ⟨ts,q,tokens,parsed,run,flag⟩
    obtain ⟨last,runs⟩ := file_iff.mp run
    exact ⟨ts,q,last,tokens,parsed,runs,flag⟩
  · rintro ⟨ts,q,last,tokens,parsed,runs,flag⟩
    exact ⟨ts,q,tokens,parsed,file_iff.mpr ⟨last,runs⟩,flag⟩

theorem verified {raw header body : String} {ts : Runtime.Tokens} {unresolved : Bool}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : BufferBoundary.lex body = .ok ts) (parsed : BufferBoundary.parse ts = some p)
    (ok : BufferBoundary.approved unresolved p = true) (strict : Bool) :
    Verified unresolved strict (script strict raw) :=
  verified_iff.mpr (BufferBoundary.verified bind comment tokens parsed ok strict)

end JsProof.Test262.BufferBoundaryComposition
