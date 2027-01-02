import JModelUnicodeRun
import JModelSpelling

/-!
Name binding is checked for every admissible top-level environment.
The execution exposes the intermediate store after instantiation and
can resume a client in the store after the final initializer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.BindingCommands
open Test262 Test262.Unicode.Read
open Values (Text)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching require require_iff)
variable {s t u : Objects.TopLevel.Env} {xs ys : List Unicode.Read.Command}
  {x : Text} {n : Nat} {strict : Bool} {src input : String}

def code (strict : Bool) (xs : List Unicode.Read.Command) :
    Code Objects.TopLevel.Env Objects.TopLevel.Env :=
  (Commands.block (UnicodeEnv.declare strict) (declared xs)).bind fun _ =>
    .read fun h => (Flow.Series.compile (step strict) xs).bind fun _ => .done h

theorem trace_iff :
    ReadProgram.Trace (code strict xs) s u t ↔
      Commands.Trace (UnicodeEnv.declare strict) s (declared xs) u ∧
      Unicode.Read.Trace strict u xs t := by
  rw [ReadProgram.Trace,Flow.VM.execution_iff,code,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,init,next⟩
    rw [Runs.read_iff,Runs.bind_iff] at next
    obtain ⟨⟨⟩,_,run,done⟩ := next
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
    exact ⟨Flow.VM.execution_iff.mpr init,body.mp run⟩
  · rintro ⟨init,run⟩
    exact ⟨(),u,Flow.VM.execution_iff.mp init,.read (Runs.bind_iff.mpr ⟨(),t,body.mpr run,.done⟩)⟩

variable {cs : Unicode.Read.Input}

def Certificate (strict : Bool) (cs : Unicode.Read.Input) (xs : List Unicode.Read.Command) :=
  ReadProgram.Total (ReadProgram.spelled String.ofList cs) Unicode.Read.program
    (code strict) (String.ofList cs) xs
    (fun h => Unicode.Ready false h (declared xs))
    (fun h mid _ => UnicodeEnv.Created strict h (declared xs) mid)

theorem outcome (ok : Certificate strict cs xs)
    (ready : Unicode.Ready false s (declared xs)) :
    Unicode.Read.Outcome strict s xs := by
  obtain ⟨mid,last,ran,installed⟩ := ok.all _ ready
  exact ⟨mid,last,UnicodeEnv.variables_iff.mpr installed,
    (trace_iff.mp (ReadProgram.actual_iff.mp ran).2).2⟩

def Source (strict : Bool) (src : String) :=
  ∃ h cs xs, src = script strict (h ++ String.ofList cs) ∧ headerOK h = true ∧
    (declared xs).isEmpty = false ∧ Certificate strict cs xs

theorem file : Unicode.Read.Pass strict src ↔ Source strict src := by
  constructor
  · rintro ⟨xs,⟨h,cs,same,valid,parsed⟩,names,all,_⟩
    refine ⟨h,cs,xs,same,valid,names,⟨⟨_,Unicode.empty_ready false _⟩,?_⟩⟩
    intro env ready
    obtain ⟨mid,last,installed,run⟩ := all env ready
    have fresh := UnicodeEnv.variables_iff.mp installed
    exact ⟨mid,last,ReadProgram.actual_spelled.mpr
      ⟨rfl,parsed,trace_iff.mpr ⟨fresh.1,run⟩⟩,fresh⟩
  · rintro ⟨h,cs,xs,same,valid,names,cert⟩
    obtain ⟨_,lex,parsed⟩ := cert.parsed
    obtain ⟨_,rfl⟩ := ReadProgram.spelling.mp lex
    exact ⟨xs,⟨h,cs,same,valid,parsed⟩,names,fun _ => outcome cert,
      outcome cert (Unicode.empty_ready false _)⟩

end JsProof.JSCert.Registered.BindingCommands
