import JModelUriMatrix
import JModelReadProgram

/-!
Replay the same decoded program for every ready realm and every
message assignment. The report includes the exit counters and exact
allocation total. Resumption keeps the newly allocated error objects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.UriFailure
open Objects Test262 Test262.UriReject
open Test262.ErrorFamily (World Message)
open Values (Text)
open Flow.Linear (Code machine require require_iff)
open Flow (Runs)
variable {h t u : World} {s : Text} {m : UriCodec.Mode} {msg : Message}
  {a : UriReject.Program} {i n : Nat}

variable {out : Exit} {plan : Messages} {input src : String} {strict : Bool}
  {ts : Runtime.Tokens}

def program (plan : Messages) (a : UriReject.Program) : Code World Exit :=
  (matrix a plan).bind fun _ => .done (finish a)

theorem executed (ready : Ready h) :
    ReadProgram.Trace (program plan a) h out t ↔
    Runs machine (matrix a plan) h () t ∧ out = finish a ∧ Ready t := by
  rw [ReadProgram.Trace,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,run,endStep⟩
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp endStep
    exact ⟨run,rfl,(matrix_sound ready run).1⟩
  · rintro ⟨run,rfl,_⟩; exact ⟨(),t,run,.done⟩

theorem possible :
    Executes a h t out ↔
      Ready h ∧ ∃ plan, ReadProgram.Trace (program plan a) h out t := by
  constructor
  · rintro ⟨ready,all,rfl⟩
    obtain ⟨last,choices,run⟩ := matrix_complete ready all
    exact ⟨ready,choices,(executed ready).mpr ⟨run,rfl,last⟩⟩
  · rintro ⟨ready,choices,run⟩
    obtain ⟨steps,eq,_⟩ := (executed ready).mp run
    exact ⟨ready,(matrix_sound ready steps).2,eq⟩

def Report (a : UriReject.Program) (h t : World) (out : Exit) :=
  out.value = .undef ∧ out.errors = 0 ∧ out.index = a.hi+1 ∧ out.count = a.rows ∧
    out.previous = none ∧ t.heap.nodes.length = h.heap.nodes.length + out.count*a.shape.count

theorem report (ready : Ready h) (run : ReadProgram.Trace (program plan a) h out t) :
    Ready t ∧ Report a h t out :=
  ⟨((executed ready).mp run).2.2,postcondition (possible.mpr ⟨ready,plan,run⟩)⟩

def actual (input : String) (plan : Messages) : Code World (UriReject.Program × Exit) :=
  ReadProgram.resume UriReject.lex UriReject.parse (program plan) input (fun p r => .done (p,r))

theorem actual_iff (read : UriReject.lex input = .ok ts) (parsed : UriReject.parse ts = some a) :
    ReadProgram.Trace (actual input plan) h (a,out) t ↔
    ReadProgram.Trace (program plan a) h out t := by
  rw [actual,ReadProgram.Trace,ReadProgram.resume_iff]
  constructor
  · rintro ⟨_,_,_,_,lex,parse,run,done⟩
    cases read.symm.trans lex
    cases parsed.symm.trans parse
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp (Flow.VM.execution_iff.mp done)
    cases eq
    exact run
  · exact fun run => ⟨ts,a,out,t,read,parsed,run,Flow.VM.execution_iff.mpr .done⟩

def Source (strict : Bool) (src : String) :=
  ∃ header input ts a, src = script strict (header ++ input) ∧ headerOK header = true ∧
    UriReject.lex input = .ok ts ∧ UriReject.parse ts = some a ∧ Covers a ∧
    ∀ (h : World) (plan : Messages), Ready h → ∃ t out,
      ReadProgram.Trace (actual input plan) h (a,out) t ∧ Ready t ∧ Report a h t out

theorem file : UriReject.Pass strict src ↔ Source strict src := by
  constructor
  · rintro ⟨tokens,p,⟨header,body,eq,valid,read⟩,parsed,cover,_⟩
    refine ⟨header,body,tokens,p,eq,valid,read,parsed,cover,?_⟩
    intro w choices ready
    obtain ⟨last,stable,steps⟩ := matrix_total cover ready choices
    have trace := (executed ready).mpr ⟨steps,rfl,stable⟩
    exact ⟨last,_,(actual_iff read parsed).mpr trace,report ready trace⟩
  · rintro ⟨header,body,tokens,p,eq,valid,read,parsed,cover,all⟩
    refine ⟨tokens,p,⟨header,body,eq,valid,read⟩,parsed,cover,?_⟩
    intro w ready
    obtain ⟨last,response,run,stable,observation⟩ := all w (fun _ _ => .absent) ready
    exact ⟨last,response,stable,possible.mpr ⟨ready,_,(actual_iff read parsed).mp run⟩,observation⟩

theorem resume {Q R A : Type} {exp : Flow.Expansion World Q R} {v : A}
    {next : UriReject.Program → Exit → Flow.Plan World Q R A}
    (read : UriReject.lex input = .ok ts) (parsed : UriReject.parse ts = some a)
    (ran : ReadProgram.Trace (actual input plan) h (a,out) t) :
    Flow.VM.Trace exp
        (Flow.VM.start (ReadProgram.resume UriReject.lex UriReject.parse (program plan) input next) h)
        (Flow.VM.start (.done v) u) ↔
    Flow.VM.Trace exp (Flow.VM.start (next a out) t) (Flow.VM.start (.done v) u) :=
  ReadProgram.continue_iff read parsed ((actual_iff read parsed).mp ran)

end JsProof.JSCert.Registered.UriFailure
