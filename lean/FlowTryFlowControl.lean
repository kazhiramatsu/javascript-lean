import FlowAnnexEvalCells
import Test262ThrowValueControl

/-!
Optional catch and finally are independent subprograms. Abrupt
completion is returned as data with its poststate. A blocked operation
has no successful trace, even inside a protected statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryFlowComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open TryFlow (Action Handler)
variable {S V : Type} {s t u : S} {v : V} {r q : TryFlow.Result V}
  {a b : Action S V} {x y : Code S (TryFlow.Result V)}

abbrev Block (S V : Type) := Code S (TryFlow.Result V)
abbrev Catch (S V : Type) := V → Block S V

def Implements (x : Block S V) (a : Action S V) : Prop := ∀ s, effect x s = a s

def Handles : Option (Catch S V) → Option (Handler S V) → Prop
  | none,none => True
  | some k,some c => ∀ value, Implements (k value) (c value)
  | _,_ => False

def Cleans : Option (Block S V) → Option (Action S V) → Prop
  | none,none => True
  | some f,some c => Implements f c
  | _,_ => False

variable {k : Option (Catch S V)} {c : Option (Handler S V)}
  {f : Option (Block S V)} {d : Option (Action S V)}

def handle (k : Option (Catch S V)) (r : TryFlow.Result V) : Block S V :=
  match k,r.fault with
  | some catchBody,some payload => catchBody payload
  | _,_ => .done r

theorem handle_eq (h : Handles k c) (r : TryFlow.Result V) (s : S) :
    effect (handle k r) s = TryFlow.handle c (r,s) := by
  cases k <;> cases c
  · rfl
  · exact False.elim h
  · exact False.elim h
  · unfold handle TryFlow.handle
    dsimp only
    cases r.fault with
    | none => rfl
    | some x => exact h x s

theorem handle_iff (h : Handles k c) :
    Trace (handle k r) s q t ↔ TryFlow.Handled c (r,s) (q,t) := by
  rw [Trace,trace_iff,handle_eq h,TryFlow.handled_iff]

def clean (undef : V) (f : Option (Block S V)) (pending : TryFlow.Result V) : Block S V :=
  match f with
  | none => .done (pending.fill undef)
  | some finish => finish.bind fun outcome =>
    .done ((if outcome.normalExit then pending else outcome).fill undef)

theorem clean_eq (h : Cleans f d) (undef : V) (r : TryFlow.Result V) (s : S) :
    effect (clean undef f r) s = TryFlow.clean undef d (r,s) := by
  cases f <;> cases d
  · rfl
  · exact False.elim h
  · exact False.elim h
  · rw [clean,sequence,h s,TryFlow.clean]
    apply continue_eq
    rintro ⟨out,t⟩
    dsimp only
    cases out.normalExit <;> rfl

theorem clean_iff (h : Cleans f d) :
    Trace (clean v f r) s q t ↔ TryFlow.Cleaned v d (r,s) (q,t) := by
  rw [Trace,trace_iff,clean_eq h,TryFlow.cleaned_iff]

theorem preserved {q' : Option V} (hit : Trace y s (.normal q') t) :
    Trace (clean v (some y) r) s (r.fill v) t :=
  bind_iff.mpr ⟨_,_,hit,done_iff.mpr ⟨rfl,rfl⟩⟩

theorem replaced (hit : Trace y s q t) (abrupt : q.normalExit = false) :
    Trace (clean v (some y) r) s (q.fill v) t := by
  refine bind_iff.mpr ⟨_,_,hit,done_iff.mpr ⟨?_,rfl⟩⟩
  rw [abrupt]; rfl

end JsProof.Test262.TryFlowComposition
