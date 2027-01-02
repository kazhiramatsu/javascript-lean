import JModelConstructEffects
import JModelBoundProgram

/-!
Tie the generated code to the outer source. Clients get a completion
and the current bindings. They may call a successfully created function
on new arguments without repeating the constructor or its effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.FunctionMaker
open Test262 Test262.DynamicFunction
open Objects.DynamicFunction (Ordered Prepared separate)
open OrderedActions (chain)
open Flow (Runs)
open Flow.Linear (effect machine fetch fetching insist insisting)
variable {s t u z : Trace} {a b v : Item} {e y : Scalar} {m : Method} {x : String}
  {args : List Argument} {builder : Builder} {r : Creation} {f : DynamicFunction.Code}
  {actuals : List Item} {out : Returned} {src : Objects.DynamicFunction.Source}

variable {p : DynamicFunction.Program} {strict : Bool} {input raw : String}

def code (p : DynamicFunction.Program) : Flow.Linear.Code Trace Creation :=
  (construct allow p.builder).bind fun r => insist (accepted p.outcome r) <|
    (series r p.checks).bind fun _ => .done r

def Report (p : DynamicFunction.Program) (s : Trace) (r : Creation) (t : Trace) :=
  ∃ mid, Created s p.builder r mid ∧ accepted p.outcome r = true ∧
    DynamicFunction.Sequence r mid p.checks t

theorem trace_iff : ReadProgram.Trace (code p) s r t ↔ Report p s r t := by
  rw [ReadProgram.Trace,Flow.VM.execution_iff,code,Runs.bind_iff]
  constructor
  · rintro ⟨_,mid,first,rest⟩
    obtain ⟨ok,rest⟩ := insisting.mp rest
    obtain ⟨⟨⟩,_,run,done⟩ := Runs.bind_iff.mp rest
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
    exact ⟨mid,created.mp first,ok,sequence.mp run⟩
  · rintro ⟨mid,actual,ok,checks⟩
    exact ⟨r,mid,created.mpr actual,insisting.mpr ⟨ok,Runs.bind_iff.mpr
      ⟨(),t,sequence.mpr checks,.done⟩⟩⟩

def Certificate (input : String) (p : DynamicFunction.Program) :=
  ReadProgram.Total DynamicFunction.lexAll DynamicFunction.parse code input p
    (fun h => h = DynamicFunction.start p) (Report p)

def Source (strict : Bool) (src : String) :=
  ∃ h input p, src = script strict (h ++ input) ∧ headerOK h = true ∧ Certificate input p

theorem file : DynamicFunction.Pass strict raw ↔ Source strict raw := by
  constructor
  · rintro ⟨tokens,p,⟨header,input,same,valid,lex⟩,parsed,r,mid,t,first,ok,ran⟩
    have report : Report p (DynamicFunction.start p) r t := ⟨mid,first,ok,ran⟩
    refine ⟨header,input,p,same,valid,⟨⟨_,rfl⟩,?_⟩⟩
    rintro _ rfl
    exact ⟨r,t,(ReadProgram.actual_of_parse lex parsed).mpr (trace_iff.mpr report),report⟩
  · rintro ⟨header,input,p,same,valid,cert⟩
    obtain ⟨r,t,run,mid,first,ok,ran⟩ := cert.all _ rfl
    obtain ⟨⟨tokens,lex,parsed⟩,_⟩ := ReadProgram.actual_iff.mp run
    exact ⟨tokens,p,⟨header,input,same,valid,lex⟩,parsed,r,mid,t,first,ok,ran⟩

def callAgain (args : List Argument) (_ : DynamicFunction.Program) :
    Creation → RunResult Returned
  | .created f => call f args
  | _ => .blocked "construction did not produce a callable function"

theorem again (made : ReadProgram.Trace
      (ReadProgram.actual DynamicFunction.lexAll DynamicFunction.parse code input) s
      (p,.created f) t) :
    Runs machine (ReadProgram.resume DynamicFunction.lexAll DynamicFunction.parse code
      input (callAgain args)) s (.ok out) u ↔ Called f t args out u := by
  rw [ReadProgram.next_iff made]
  exact called

theorem rejected (no : ∀ f, r ≠ .created f) (cert : Report p s r t) :
    Created s p.builder r t ∧
      ∀ q ∈ p.checks, ∃ name value, q = .assigned name value ∧ readBinding t name = some value.value := by
  obtain ⟨_,first,_,checks⟩ := cert
  obtain ⟨rfl,read⟩ := only_reads no (sequence.mpr checks)
  exact ⟨first,read⟩

end JsProof.JSCert.Registered.FunctionMaker
