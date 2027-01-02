import FlowTryCatchEnvironment

/-!
The handler's parameter is a new temporary frame. On every
completion, including a throw, restore just the caller's inner
bindings. Heap and outer frame updates survive this restoration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryCatchComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryCatch (World V context scopes)
open TryFlowComposition (Implements)
variable {s t : World} {strict : Bool} {name : String} {v : V} {out : TryFlow.Result V}

variable {cells : TryCatch.Frame} {body : Statement} {k : Handler}
  {a : TryCatch.Action} {c : TryCatch.Handler}

def localBlock (cells : TryCatch.Frame) (body : Statement) : Statement :=
  .read fun h => .write (TryCatch.enter h cells)
    (body.bind fun result => .read fun u =>
      .write (TryCatch.enter u h.extra.inside) (.done result))

theorem local_eq (hit : Implements body a) (cells s) :
    effect (localBlock cells body) s = TryCatch.localBlock cells a s := by
  rw [localBlock,effect,effect,sequence,hit _,TryCatch.localBlock]
  apply continue_eq
  rintro ⟨_,_⟩;rfl

theorem local_iff : Trace (localBlock cells body) s out t ↔
    ∃ u, Trace body (TryCatch.enter s cells) out u ∧ t = TryCatch.enter u s.extra.inside := by
  rw [Trace,trace_iff,localBlock,effect,effect,sequence]
  constructor
  · intro run
    obtain ⟨⟨r,u⟩,first,last⟩ := GeneratorMeta.unpack run
    change some (r,TryCatch.enter u s.extra.inside) = some (out,t) at last
    cases last
    exact ⟨_,trace_iff.mpr first,rfl⟩
  · rintro ⟨u,run,rfl⟩
    rw [trace_iff.mp run];rfl

theorem restored (hit : Trace (localBlock cells body) s out t) :
    t.extra.inside = s.extra.inside ∧ ∃ u,
      Trace body (TryCatch.enter s cells) out u ∧ t.nodes = u.nodes ∧ t.extra.lexical = u.extra.lexical := by
  obtain ⟨u,first,rfl⟩ := local_iff.mp hit
  exact ⟨rfl,u,first,rfl,rfl⟩

def catchAs (name : String) (body : Statement) : Handler :=
  fun x => localBlock [(name,x)] body

theorem catchAs_eq (hit : Implements body a) (name x) :
    Implements (catchAs name body x) (TryCatch.catchAs name a x) :=
  local_eq hit [(name,x)]

def accept (body : Statement) (handler : Handler) : Code World Unit :=
  (TryFlowComposition.protect .undef body (some handler) none).bind fun
    | .normal _ => .done ()
    | _ => .blocked "uncaught completion"

theorem accept_eq (first : Implements body a) (handle : ∀ x, Implements (k x) (c x)) (s) :
    store (accept body k) s = TryCatch.accept a c s := by
  rw [accept,store_bind,TryFlowComposition.protect_eq (d := none) (f := none)
    (k := some k) (c := some c)
    first handle (by exact trivial),TryCatch.accept]
  apply continue_eq
  rintro ⟨r,u⟩; cases r <;> rfl

theorem accept_iff (first : Implements body a) (handle : ∀ x, Implements (k x) (c x)) :
    Trace (accept body k) s () t ↔ TryCatch.Accepted a c s t := by
  rw [Trace,store_trace,accept_eq first handle,TryCatch.accept_iff]

end JsProof.Test262.TryCatchComposition
