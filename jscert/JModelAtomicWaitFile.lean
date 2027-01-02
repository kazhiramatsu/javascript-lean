import JModelAtomicWaitLoop

/-!
The same proof can record the event history, ignore it, or keep it
beside an arbitrary store. The store projection can contain the actual
backing bytes and wait queues, which the admitted probes never touch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.WaitEvents
open Test262 Test262.AtomicWaitGate
open Flow.Linear (Code)
open AsyncMachine (Ends)
variable {S : Type} {p : AtomicWaitGate.Program} {mode : Bool}

def scriptPlan (p : AtomicWaitGate.Program) (mark : Record S) (k : ResumePlan S) : Code S Nat :=
  Flow.Linear.insist (!p.probes.isEmpty)
    ((loop p.context mark k p.probes).bind fun _ => .done (p.count))

def Result (p : AtomicWaitGate.Program) :=
  ∀ (T : Type) (mark : Record T) (k : ResumePlan T) s,
    Ends (scriptPlan p mark k) s p.count ((history p.context p.probes).foldl mark s)

theorem result_iff : Result p ↔ ∃ n, AtomicWaitGate.Runs mode p n := by
  constructor
  · intro all
    obtain ⟨nonempty,run⟩ := AsyncMachine.checked.mp (all Unit (fun s _ => s) blocked ())
    obtain ⟨⟨⟩,_,trace,_⟩ := AsyncMachine.bind.mp run
    exact ⟨_,(Bool.not_eq_true' ..).mp nonempty,refuses_wait trace,rfl⟩
  · rintro ⟨n,run⟩ T mark k s
    exact AsyncMachine.checked.mpr ⟨(Bool.not_eq_true' ..).mpr run.present,
      AsyncMachine.bind.mpr ⟨_,_,run_all run.every mark k s,AsyncMachine.relation.mpr .done⟩⟩

def note : Record (List Event × S) := fun (seen,h) e => (seen ++ [e],h)

theorem log (ok : Result p) (k : ResumePlan (List Event × S)) (seen : List Event) (s : S) :
    Ends (scriptPlan p note k) (seen,s) p.count (seen ++ history p.context p.probes,s) := by
  have recorded (es : List Event) (prefixEvents : List Event) :
      es.foldl note (prefixEvents,s) = (prefixEvents ++ es,s) := by
    induction es generalizing prefixEvents with
    | nil => rw [List.foldl_nil,List.append_nil]
    | cons e es ih =>
      rw [List.foldl_cons,note,ih,List.append_assoc]
      rfl
  have trace := ok _ note k (seen,s)
  rw [recorded] at trace
  exact trace

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} :
    AtomicWaitGate.Pass mode src ↔ Accepted sys w AtomicWaitGate.lex
      AtomicWaitGate.parse mode src Result := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,n,lex,parsed,run⟩
    exact ⟨ts,p,lex,parsed,(result_iff (mode := mode)).mpr ⟨n,run⟩⟩
  · rintro ⟨ts,p,lex,parsed,ok⟩
    obtain ⟨n,run⟩ := (result_iff (mode := mode)).mp ok
    exact ⟨ts,p,n,lex,parsed,run⟩

end JsProof.JSCert.Registered.WaitEvents
