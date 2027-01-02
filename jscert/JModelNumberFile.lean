import JModelNumberSeries
import JModelBoundProgram

/-!
Initialize the optional derived class on the supplied number realm. The
source certificate is nonempty and any caller can resume on the exact
post-state, including after caught exceptions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.NumberMethod
open Test262 Test262.NumberFormat Values
open ObjectBox (World State Brand put)
open GeneratorMeta (V key flag num)
open AssignmentProperty (Layout)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching insisting require require_iff)
variable {h t u z : World} {self param : V} {x : Option Number} {m : Method}
  {out : Reply} {converted : ConvertedValue} {arg : Argument} {req : Request}
  {cls : Option Layout} {cmd : NumberFormat.Command} {xs ys cs : List NumberFormat.Command}
variable {d : Bool} {p : NumberFormat.Program} {strict : Bool} {src body : String}

def beginWith : Bool → Code World (Option Layout)
  | false => .done none
  | true => .action (fun s => do
      let (c,t) ← ClassBoxed.prepare .number "N" s
      return (some c,t)) "cannot create the derived Number class"

theorem begin_iff : Runs machine (beginWith d) realm cls h ↔ Started cls h d := by
  cases d with
  | false =>
    rw [beginWith,Runs.done_iff,Started]
    exact and_congr eq_comm eq_comm
  | true => exact Runs.action_iff.trans (startState_iff (derived := true))

def compile (p : NumberFormat.Program) : Code World Unit :=
  (beginWith p.derived).bind fun cls => sequence cls p.commands

theorem execution : ReadProgram.Trace (compile p) realm () t ↔ Passed p t := by
  rw [ReadProgram.Trace,Flow.VM.execution_iff,compile,Runs.bind_iff,Passed]
  exact exists_congr fun _ => exists_congr fun _ => and_congr begin_iff sequence_iff

def Certificate (body : String) (p : NumberFormat.Program) :=
  ReadProgram.Total NumberFormat.lexAll NumberFormat.parse compile body p
    (fun h => h = realm) (fun _ _ t => Passed p t)

def Source (strict : Bool) (src : String) :=
  ∃ header body p, src = script strict (header ++ body) ∧ headerOK header = true ∧ Certificate body p

theorem file : NumberFormat.Pass strict src ↔ Source strict src := by
  constructor
  · rintro ⟨ts,q,w,⟨header,input,same,ok,read⟩,parsed,run⟩
    refine ⟨header,input,q,same,ok,⟨⟨realm,rfl⟩,?_⟩⟩
    rintro _ rfl
    exact ⟨(),w,(ReadProgram.actual_of_parse read parsed).mpr (execution.mpr run),run⟩
  · rintro ⟨header,input,q,same,ok,cert⟩
    obtain ⟨_,w,path,ran⟩ := cert.all realm rfl
    obtain ⟨⟨ts,read,parsed⟩,_⟩ := ReadProgram.actual_iff.mp path
    exact ⟨ts,q,w,⟨header,input,same,ok,read⟩,parsed,ran⟩

theorem resume {A Q R : Type} {next : NumberFormat.Program → Unit → Flow.Plan World Q R A}
    {sys : Flow.System World Q R} {a : A}
    (cert : Certificate body p) (run : Passed p t) :
    Runs sys (ReadProgram.resume NumberFormat.lexAll NumberFormat.parse compile body next)
      realm a z ↔ Runs sys (next p ()) t a z := by
  obtain ⟨ts,read,parsed⟩ := cert.parsed
  exact ReadProgram.next_iff ((ReadProgram.actual_of_parse read parsed).mpr (execution.mpr run))

end JsProof.JSCert.Registered.NumberMethod
