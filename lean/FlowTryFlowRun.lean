import FlowTryFlowControl

/-!
The intermediate completions, stores and exact order of the protected
statement are exposed at arbitrary input. Only normal completion
continues a statement sequence. Try statements fill a missing value
with undefined, sequences propagate a preceding nonempty completion.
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
variable {k : Option (Catch S V)} {c : Option (Handler S V)}
  {f : Option (Block S V)} {d : Option (Action S V)}

def protect (undef : V) (body : Block S V) (rescue : Option (Catch S V))
    (finish : Option (Block S V)) : Block S V :=
  body.bind fun first => (handle rescue first).bind (clean undef finish)

theorem protect_eq (body : Implements x a) (rescue : Handles k c) (finish : Cleans f d)
    (undef : V) (s : S) :
    effect (protect undef x k f) s = TryFlow.run undef a c d s := by
  rw [protect,sequence,body s,TryFlow.run]
  apply continue_eq
  rintro ⟨first,t⟩
  rw [sequence,handle_eq rescue]
  apply continue_eq
  rintro ⟨pending,u⟩
  exact clean_eq finish undef pending u

theorem protect_iff (body : Implements x a) (rescue : Handles k c) (finish : Cleans f d) :
    Trace (protect v x k f) s r t ↔ TryFlow.Execution v a c d s (r,t) := by
  rw [Trace,trace_iff,protect_eq body rescue finish,TryFlow.run_iff]

theorem stages : Trace (protect v x k f) s r t ↔
    ∃ first mid pending final, Trace x s first mid ∧
      Trace (handle k first) mid pending final ∧ Trace (clean v f pending) final r t := by
  rw [protect,bind_iff]
  constructor
  · rintro ⟨first,mid,one,rest⟩
    obtain ⟨pending,final,two,three⟩ := bind_iff.mp rest
    exact ⟨_,_,_,_,one,two,three⟩
  · rintro ⟨first,mid,pending,final,one,two,three⟩
    exact ⟨_,_,one,bind_iff.mpr ⟨_,_,two,three⟩⟩

def follow (x y : Block S V) : Block S V :=
  x.bind fun first =>
    match first with
    | .normal none => y
    | .normal (some u) => y.bind fun last => .done (last.fill u)
    | other => .done other

def append (a b : Action S V) : Action S V := fun s => do
  let (first,t) ← a s
  match first with
  | .normal none => b t
  | .normal (some u) => pure (TryFlow.restore u (← b t))
  | other => pure (other,t)

theorem follow_eq (left : Implements x a) (right : Implements y b) (s : S) :
    effect (follow x y) s = append a b s := by
  rw [follow,sequence,left s,append]
  apply continue_eq
  rintro ⟨out,t⟩
  cases out with
  | normal slot =>
    cases slot with
    | none => exact right t
    | some =>
      dsimp only
      rw [sequence,right t];rfl
  | _ => rfl

theorem bypass (hit : Trace x s r t) (abrupt : r.normalExit = false) :
    Trace (follow x y) s r t := by
  refine bind_iff.mpr ⟨_,_,hit,?_⟩
  cases r with
  | normal => cases abrupt
  | _ => exact done_iff.mpr ⟨rfl,rfl⟩

end JsProof.Test262.TryFlowComposition
