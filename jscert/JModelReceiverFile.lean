import JModelReceiverProgram

/-!
Two file interpretations share the reader and the invocation code.
Every admitted corpus row must also execute with the constructor
allocation independent of subject initialization.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Forwarded
open Test262 Test262.ForwardReceiver
open DescriptorScripts (Store V bindName normalObject)
open Objects.Assign (bind_some_iff)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching require require_iff)
variable {s t u w : DescriptorScripts.Store} {p : ForwardReceiver.Program}
  {v x : V} {target : ForwardReceiver.Target} {strict dynamic real : Bool}
  {src input name : String} {q : ForwardReceiver.Observation}

def Valid (dynamic : Bool) (p : ForwardReceiver.Program) :=
  BoundInvocation.distinct (names p) = true ∧ reserved p = false ∧ inScope p = true ∧
    p.dynamic = dynamic ∧ p.checks.isEmpty = false

def Source (real dynamic strict : Bool) (src : String) :=
  ∃ header input p, src = script strict (header ++ input) ∧ headerOK header = true ∧
    Valid dynamic p ∧ ∃ t, ReadProgram.Trace
      (ReadProgram.actual ForwardReceiver.lexAll ForwardReceiver.parse (code real strict) input)
      realm (p,()) t

theorem file : ForwardReceiver.Pass dynamic strict src ↔ Source false dynamic strict src := by
  constructor
  · rintro ⟨ts,p,⟨header,input,same,valid,read⟩,parsed,a,b,c,d,e,t,run⟩
    exact ⟨header,input,p,same,valid,⟨a,b,c,d,e⟩,t,(ReadProgram.actual_of_parse read parsed).mpr
      (run_iff.mpr run)⟩
  · rintro ⟨header,input,p,same,valid,⟨a,b,c,d,e⟩,t,run⟩
    obtain ⟨⟨ts,read,parsed⟩,actual⟩ := ReadProgram.actual_iff.mp run
    exact ⟨ts,p,⟨header,input,same,valid,read⟩,parsed,a,b,c,d,e,t,run_iff.mp actual⟩

def Both (dynamic strict : Bool) (src : String) :=
  ∃ header input p t, src = script strict (header ++ input) ∧ headerOK header = true ∧
    Valid dynamic p ∧ independent p = true ∧ ∀ real,
      ReadProgram.Trace
        (ReadProgram.actual ForwardReceiver.lexAll ForwardReceiver.parse (code real strict) input)
        realm (p,()) t

theorem Both.run (ok : Both dynamic strict src) (real : Bool) : Source real dynamic strict src := by
  obtain ⟨header,input,p,t,same,valid,allowed,_,runs⟩ := ok
  exact ⟨header,input,p,same,valid,allowed,t,runs real⟩

theorem replay {raw header : String} {ts : Runtime.Tokens} {both : Bool}
    (bind : raw = header ++ input) (comment : headerOK header = true)
    (read : ForwardReceiver.lexAll input = .ok ts) (parsed : ForwardReceiver.parse ts = some p)
    (accepted : ForwardReceiver.check dynamic both p = true) (safe : independent p = true)
    (strict : Bool) (allowed : both = true ∨ strict = false) :
    Both dynamic strict (script strict raw) := by
  obtain ⟨_,distinct,keys,active⟩ := scoped_script parsed
  obtain ⟨dyn,seen,t,result⟩ := justified accepted strict allowed
  refine ⟨header,input,p,t,congrArg (script strict) bind,comment,
    ⟨distinct,keys,active,dyn,seen⟩,safe,?_⟩
  intro actual
  apply (ReadProgram.actual_of_parse read parsed).mpr
  cases actual with
  | false => exact run_iff.mpr result
  | true => rw [agree safe];exact run_iff.mpr result

end JsProof.JSCert.Registered.Forwarded
