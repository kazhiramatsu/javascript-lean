import JModelResourceStart
import JModelResourcePhase
import JModelReadProgram

/-!
Composition for disposable stack Scripts. The split rule preserves the
entire resource table and symbol supply across any statement boundary.
A caller can continue on that same state with unrestricted requests.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Disposable
open Objects Test262 Test262.ResourceStack
open GeneratorMeta (V key flag)
open Flow (Runs)
open Flow.Linear (Code machine effect fetch require require_eq sequence lookup action)
variable {k : Family} {m t u : Machine} {i : ObjectId} {x : String} {op : Method}

variable {p : ResourceStack.Program} {xs ys : List ResourceStack.Command} {strict : Bool}
  {src input : String} {ts : ResourceStack.Tokens}

def body (k : Family) := Flow.Series.compile (command k)

theorem statements (strict : Bool) :
    Runs machine (body k xs) m () u ↔ Sequence k strict m xs u := by
  constructor
  · induction xs generalizing m with
    | nil =>
      intro r
      cases Flow.Series.empty.mp r
      exact .nil
    | cons c cs ih =>
      intro r
      obtain ⟨s,one,more⟩ := Flow.Series.cons.mp r
      exact .cons (command_iff.mp one) (observed strict one) (ih more)
  · intro path
    induction path with
    | nil => exact .done
    | cons ok _ _ ih => exact Flow.Series.cons.mpr ⟨_,command_iff.mpr ok,ih⟩

theorem split_sequence :
    Sequence k strict m (xs ++ ys) u ↔
      ∃ t, Sequence k strict m xs t ∧ Sequence k strict t ys u := by
  rw [← statements strict,body,Flow.Series.append]
  constructor
  · rintro ⟨_,l,r⟩; exact ⟨_,(statements _).mp l,(statements _).mp r⟩
  · rintro ⟨_,l,r⟩; exact ⟨_,(statements _).mpr l,(statements _).mpr r⟩

def program (p : ResourceStack.Program) : Code Machine Unit :=
  (entry p).bind fun _ => body p.family p.body

def Completed (strict : Bool) (p : ResourceStack.Program) (u : Machine) : Prop :=
  ∃ s, ResourceStack.start p = some s ∧ Started strict p s ∧ Sequence p.family strict s p.body u

theorem executed (strict : Bool) :
    ReadProgram.Trace (program p) m () u ↔ Completed strict p u := by
  rw [ReadProgram.Trace,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,s,one,more⟩
    exact ⟨s,entry_iff.mp one,initialized _ one,(statements _).mp more⟩
  · rintro ⟨s,one,_,more⟩
    exact ⟨(),s,entry_iff.mpr one,(statements _).mpr more⟩

def Source (strict : Bool) (src : String) :=
  ReadProgram.File lexAll parse program (realm .sync) (fun _ _ _ => True) strict src

theorem file : ResourceStack.Pass strict src ↔ Source strict src := by
  rw [Source,ReadProgram.file_iff]
  constructor
  · rintro ⟨tokens,q,lex,parsed,s,z,first,initialization,all⟩
    exact ⟨tokens,q,lex,parsed,(),z,(executed strict).mpr ⟨s,first,initialization,all⟩,trivial⟩
  · rintro ⟨tokens,q,lex,parsed,⟨⟩,z,path,_⟩
    obtain ⟨s,one,init,more⟩ := (executed strict).mp path
    exact ⟨tokens,q,lex,parsed,s,z,one,init,more⟩

theorem resume {Q R A : Type} {exp : Flow.Expansion Machine Q R}
    {next : ResourceStack.Program → Unit → Flow.Plan Machine Q R A} {answer : A}
    (read : lexAll input = .ok ts) (parsed : parse ts = some p)
    (finished : Completed strict p t) :
    Flow.VM.Trace exp (Flow.VM.start (ReadProgram.resume lexAll parse program input next) m)
        (Flow.VM.start (.done answer) u) ↔
      Flow.VM.Trace exp (Flow.VM.start (next p ()) t) (Flow.VM.start (.done answer) u) :=
  ReadProgram.continue_iff read parsed ((executed strict).mpr finished)

end JsProof.JSCert.Registered.Disposable
