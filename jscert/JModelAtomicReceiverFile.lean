import JModelAtomicDenied

/-!
Recheck the whole probe list with Float16 enabled to rule out hidden
bad probes. For every supported feature selection a valid list then
rejects all receivers before coercion and leaves the state unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.WaitReceiver
open Test262 Test262.AtomicWaitReceiver
open AtomicAccess (Request)
open AsyncMachine (Ends)
variable {S A : Type} {s t : S} {xs : List Probe} {ctx : Context}
  {p : AtomicWaitReceiver.Program} {detach mode : Bool}

def loop (ctx : Context) (req : Probe → Request S) (k : Next S A) :=
  Flow.Series.compile (trial ctx req k)

theorem unchanged (ok : ∀ q ∈ xs, q.Denied ctx)
    (req : Probe → Request S) (k : Next S A) (s : S) :
    Ends (loop ctx req k xs) s () s := by
  induction xs with
  | nil => exact AsyncMachine.relation.mpr .done
  | cons q qs ih =>
    exact AsyncMachine.bind.mpr ⟨_,_,abort (ok q (.head _)) req k s,
      ih (fun _ mem => ok _ (.tail _ mem))⟩

theorem accepts (run : Ends (loop ctx poisoned blocked xs) s () t) :
    ∀ q ∈ xs, q.Denied ctx := by
  induction xs generalizing s with
  | nil =>
    intro _ mem
    cases mem
  | cons q qs ih =>
    obtain ⟨⟨⟩,u,first,tail⟩ := AsyncMachine.bind.mp run
    intro a mem
    cases mem with
    | head => exact (distinguishes.mp first).1
    | tail _ more => exact ih tail _ more

def execute (p : AtomicWaitReceiver.Program) (half : Bool) (req : Probe → Request S)
    (k : Next S A) : Flow.Linear.Code S Nat :=
  Flow.Linear.insist p.prepared <|
    (loop p.context req k (p.active half)).bind fun _ => .done (p.count half)

def Result (detach : Bool) (p : AtomicWaitReceiver.Program) :=
  p.context.detached = detach ∧
  (detach = true → ∃ name a, p.context.setup = .view name a ∧ Transfer a) ∧
  ∀ (S A : Type) half (req : Probe → Request S) (k : Next S A) s,
    Ends (execute p half req k) s (p.count half) s

theorem result_iff :
    Result detach p ↔ p.context.detached = detach ∧
      ∃ n, AtomicWaitReceiver.Runs mode p n := by
  constructor
  · rintro ⟨same,_,ok⟩
    obtain ⟨ready,run⟩ := AsyncMachine.checked.mp (ok Unit Unit true poisoned blocked ())
    obtain ⟨⟨⟩,_,all,_⟩ := AsyncMachine.bind.mp run
    exact ⟨same,_,ready,accepts all,rfl⟩
  · rintro ⟨same,_,ok⟩
    refine ⟨same,fun detached => ok.transfer (same.trans detached),?_⟩
    intro S A half req k s
    have every : ∀ q ∈ p.active half, q.Denied p.context := by
      intro q mem
      cases half with
      | false => exact ok.every q (List.mem_filter.mp mem).1
      | true => exact ok.every q mem
    exact AsyncMachine.checked.mpr ⟨ok.setup,AsyncMachine.bind.mpr
      ⟨_,_,unchanged every req k s,AsyncMachine.relation.mpr .done⟩⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} :
    AtomicWaitReceiver.PassAs detach mode src ↔ Accepted sys w AtomicWaitReceiver.lex
      AtomicWaitReceiver.parse mode src (Result detach) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,n,lex,parsed,same,ok⟩
    exact ⟨ts,p,lex,parsed,(result_iff (mode := mode)).mpr ⟨same,n,ok⟩⟩
  · rintro ⟨ts,p,lex,parsed,ok⟩
    obtain ⟨same,n,run⟩ := (result_iff (mode := mode)).mp ok
    exact ⟨ts,p,n,lex,parsed,same,run⟩

end JsProof.JSCert.Registered.WaitReceiver
