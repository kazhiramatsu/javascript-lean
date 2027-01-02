import FlowEvalSyntaxReason

/-!
Only the first loop test can succeed in this fragment. The plan records
the binding writes and performs the test on the updated state. An abrupt
body leaves both surrounding loops before either update. The assignment
also has a normal continuation, proved separately below.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalSyntaxComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str)
open EvalSyntax (State Shell Counter Event Candidate)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {caller : Bool} {e : Event} {k : Counter} {p : EvalSyntax.Task}
  {prog : EvalSyntax.Program} {tasks xs ys : List EvalSyntax.Task} {es : List Event}


inductive Reply where
  | normal (value : V)
  | thrown (event : Event)

def allocate : Code State Nat :=
  world.lift id (GeneratorMetaComposition.fresh .plain JumpEval.instanceObject)

theorem allocate_eq (s : State) :
    effect allocate s = some (s.error,s.raised) := rfl

def attempt (text : Text) : Code State Reply :=
  (check text).bind fun q => allocate.bind fun i => .done (.thrown ⟨q,i⟩)

def Abrupt (body : Code State Reply) (s : State) (result : Option (Reply × State)) :=
  effect body s = result ∧ ∀ r t, result = some (r,t) → ∃ e, r = .thrown e

theorem attempt_eq (text : Text) (s : State) :
    Abrupt (attempt text) s ((EvalSyntax.diagnose text).map fun q =>
      (.thrown ⟨q,s.error⟩,s.raised)) := by
  rw [Abrupt,attempt,sequence,check_eq]
  cases EvalSyntax.diagnose text with
  | none => exact ⟨rfl,fun _ _ h => nomatch h⟩
  | some q =>
    refine ⟨rfl,?_⟩
    intro r t h
    cases h
    exact ⟨_,rfl⟩

def requireThrow (body : Code State Reply) : Code State Reply :=
  body.bind fun
  | .normal _ => .blocked "expected abrupt completion"
  | .thrown e => .done (.thrown e)

def pending (body : Code State Reply) : Code State Reply :=
  body.bind fun
  | .normal v => (set "value" v).bind fun _ => .done (.normal v)
  | .thrown e => .done (.thrown e)

def firstRound (k : Counter) (body : Code State Reply) : Code State Reply :=
  (modify fun s => k.write s 0).bind fun _ => .read fun s =>
    fetch (k.test s) fun yes => insist yes (body.bind fun
    | .normal _ => (update k.advance).bind fun _ => .blocked "beyond the first iteration"
    | .thrown e => .done (.thrown e))

theorem pending_normal {body : Code State Reply} {v}
    (hit : Trace body s (.normal v) t) :
    Trace (pending body) s (.normal v) (t.set "value" v) :=
  bind_iff.mpr ⟨_,_,hit,trace_iff.mpr rfl⟩

variable {body : Code State Reply} {result : Option (Reply × State)}

theorem Abrupt.bind (h : Abrupt body s result)
    (next : Reply → Code State Reply) (propagates : ∀ e, next (.thrown e) = .done (.thrown e)) :
    Abrupt (body.bind next) s result := by
  refine ⟨?_,h.2⟩
  rw [sequence,h.1]
  cases hr : result with
  | none => rfl
  | some pair =>
    obtain ⟨r,t⟩ := pair
    obtain ⟨e,rfl⟩ := h.2 _ _ hr
    dsimp only [Option.bind,Bind.bind]
    rw [propagates];rfl

theorem Abrupt.requireThrow (h : Abrupt body s result) : Abrupt (requireThrow body) s result :=
  h.bind _ (fun _ => rfl)

theorem Abrupt.pending (h : Abrupt body s result) : Abrupt (pending body) s result :=
  h.bind _ (fun _ => rfl)

theorem Abrupt.first (k : Counter) (h : Abrupt body (k.write s 0) result) :
    Abrupt (firstRound k body) s result := by
  rw [Abrupt,firstRound,resume,modify_eq]
  dsimp only [Option.bind,Bind.bind]
  rw [effect,(EvalSyntax.entered k s).1]
  exact h.bind (fun
    | .normal _ => (update k.advance).bind fun _ => .blocked "beyond the first iteration"
    | .thrown e => .done (.thrown e)) (fun _ => rfl)

def protect (site : Shell) (body : Code State Reply) : Code State Reply :=
  match site with
  | .guardIf | .named => requireThrow body
  | .target => requireThrow (pending body)
  | .helper => body
  | .nested => requireThrow (firstRound .outer (firstRound .inner body))
  | .localLoop => requireThrow (firstRound .localIndex (requireThrow body))

theorem protected_throw (site : Shell) (h : Abrupt body (site.before s) result) :
    Abrupt (protect site body) s result := by
  cases site with
  | guardIf | named => exact h.requireThrow
  | helper => exact h
  | target => exact h.pending.requireThrow
  | nested => exact (Abrupt.first .outer (Abrupt.first .inner h)).requireThrow
  | localLoop => exact (Abrupt.first .localIndex h.requireThrow).requireThrow

theorem protect_eq (site : Shell) (text : Text) (s : State) :
    effect (protect site (attempt text)) s = (EvalSyntax.diagnose text).map fun q =>
      (.thrown ⟨q,(site.before s).error⟩,(site.before s).raised) :=
  (protected_throw site (attempt_eq text _)).1

end JsProof.Test262.EvalSyntaxComposition
