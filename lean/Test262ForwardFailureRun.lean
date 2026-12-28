import Test262ForwardFailureCause

/-! Prove the origin independently of the tested constructor. In the
legacy typeof branch both call sites are parsed, and only the site
selected by IsCallable is evaluated. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ForwardFailure
open DescriptorScripts (Store V)
open Objects.FunctionGate (usable)
open FunctionGate (active initial)

def guarded (h : Store) (p : Probe) : Option Store := do
  let (origin,t) ← rejected h p.request
  guard (decide (origin = p.expected))
  return t

def Passed (h : Store) (p : Probe) (t : Store) :=
  p.request.path.home = p.expected ∧
    ∃ vs, arguments h p.request.inputs = (vs,t) ∧ Rejected t p.request.path vs

theorem origin_checked {h p t} (hit : guarded h p = some t) : Passed h p t := by
  obtain ⟨⟨err,s⟩,cause,more⟩ := Objects.Assign.bind_some_iff.mp hit
  obtain ⟨matchRealm,eq⟩ := DescriptorScripts.guard_then.mp more
  cases eq
  obtain ⟨rfl,evidence⟩ := from_method cause
  exact ⟨of_decide_eq_true matchRealm,evidence⟩

def sequence (h : Store) : List Probe → Option Store
  | [] => some h
  | p :: rest => do sequence (← guarded h p) rest

inductive Completed : Store → List Probe → Store → Prop where
  | done : Completed h [] h
  | next : Passed h p s → Completed s rest t → Completed h (p::rest) t

theorem complete {h ps t} (ok : sequence h ps = some t) : Completed h ps t := by
  induction ps generalizing h with
  | nil => cases ok; exact .done
  | cons p rest ih =>
    obtain ⟨s,step,tail⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .next (origin_checked step) (ih tail)

def conditional (c : Conditional) : Bool :=
  let (x,s) := value initial (.regexp c.pattern)
  if usable active s x then false
  else
    let (args,t) := arguments s c.elseArgs
    invoke t (.native c.elseMethod) (x::args)

def Branch (c : Conditional) :=
  ∃ x s args t, value initial (.regexp c.pattern) = (x,s) ∧ usable active s x = false ∧
    arguments s c.elseArgs = (args,t) ∧ Rejected t (.native c.elseMethod) (x::args)

theorem branch {c} (ok : conditional c = true) : Branch c := by
  have no := regexp_noncallable (body := c.pattern) (h := initial) (Nat.le_refl _) rfl
  unfold conditional at ok
  exact ⟨_,_,_,_,rfl,no,rfl,caused ok⟩

def check (remote : Bool) (p : Program) : Bool :=
  (p.realm == remote) && match p with
    | .probes _ ps => !ps.isEmpty && (sequence initial ps).isSome
    | .conditional c => conditional c

def Verified (remote : Bool) (p : Program) :=
  p.realm = remote ∧ match p with
    | .probes _ ps => ps.isEmpty = false ∧ ∃ t, Completed initial ps t
    | .conditional c => Branch c

theorem verified {remote p} (yes : check remote p = true) : Verified remote p := by
  unfold check at yes
  obtain ⟨selected,succeeded⟩ := Bool.and_eq_true_iff.mp yes
  refine ⟨beq_iff_eq.mp selected,?_⟩
  cases p with
  | conditional c => exact branch succeeded
  | probes r ps =>
    obtain ⟨seen,ran⟩ := Bool.and_eq_true_iff.mp succeeded
    rw [Bool.not_eq_true'] at seen
    cases e : sequence initial ps with
    | none => rw [e] at ran; cases ran
    | some t => exact ⟨seen,t,complete e⟩

end JsProof.Test262.ForwardFailure
