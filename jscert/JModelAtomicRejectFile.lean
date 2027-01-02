import JModelAtomicRejectTrials
import JModelPipeline

/-!
The diagnostic text follows the actual iteration order. Both the
constants in the source and the receiver failures are checked.
No exception by the caller-supplied index hook can replace a TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicRejectFile
open Test262 Test262.AtomicReject AtomicRejectTrials
open AsyncMachine (Ends)
variable {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} {p : AtomicReject.Program} {log : List Message}

def Evidence (p : AtomicReject.Program) (log : List Message) :=
  p.op.waitable = false ∧ p.args = arguments p.op ∧
  p.left = headText p.op ∧ p.right = tailText p.op ∧
  ∀ (S A : Type) (req : AtomicAccess.Request S) (resume : Resume S A) (u : S),
    Ends (trials p req resume positions) u log u

theorem evidence_iff : Evidence p log ↔ AtomicReject.Runs strict p log := by
  constructor
  · rintro ⟨op,args,head,tail,all⟩
    have trial := all Unit Unit (fun s => (.error .rangeError,s))
      (fun _ => .blocked "receiver must fail first") ()
    exact ⟨op,args,head,tail,(AsyncMachine.unique trial
      (walk p _ _ (fun _ h => (roster h).2) ())).1⟩
  · intro h
    refine ⟨h.integerOperation,h.shape,h.first,h.final,?_⟩
    intro S A req resume u
    rw [h.reports]
    exact walk p req resume (fun _ m => (roster m).2) u

theorem messages (h : Evidence p log) :
    log.length = 32 ∧ log = positions.map (fun (f,e) =>
      (f,e,headText p.op ++ Assignments.ascii e.name ++ tailText p.op)) := by
  have ok := (evidence_iff (strict := false)).mp h
  refine ⟨ok.count,?_⟩
  rw [ok.reports,reports]
  have same (e) : p.diagnostic e =
      headText p.op ++ Assignments.ascii e.name ++ tailText p.op := by
    rw [Program.diagnostic,ok.first,ok.final]
  generalize positions = ps
  induction ps with
  | nil => rfl
  | cons x ps ih =>
    obtain ⟨f,e⟩ := x
    rw [List.map_cons,List.map_cons,ih]
    exact congrArg (fun v => (f,e,v) :: _) (same e)

theorem file : AtomicReject.Pass strict src ↔
    Accepted sys s AtomicReject.lex AtomicReject.parse strict src (fun p => ∃ l, Evidence p l) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,b,k,h,r,done⟩ => ⟨ts,b,h,r,k,evidence_iff.mpr done⟩,
    fun ⟨ts,b,h,r,k,done⟩ => ⟨ts,b,k,h,r,evidence_iff.mp done⟩⟩

end JsProof.JSCert.Registered.AtomicRejectFile
