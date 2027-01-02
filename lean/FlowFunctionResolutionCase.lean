import FlowFunctionResolutionCells

/-!
Each syntactic branch determines its own operational state type, initial
state and plan. A value-only client can project out that state. A future
program can consume the state directly through the same VM. The dependent
store type rules out both empty placeholders and invalid state tags.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionResolutionComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (World State Frame Env enter bodyAt)
open FunctionNew (Form base)
open FunctionResolution (Mode string)
open VariableGlobal (Reference value global)
open VariableHoist (populate)
variable {A B S : Type} {g t : Object} {h u : World} {i j : ObjectId} {x y : V}
  {strict : Bool} {p : FunctionResolution.Program}

structure CasePlan (A : Type) where
  Storage : Type
  initial : Storage
  program : Code Storage A

def view (x : Code S A) (s : S) : Option A := (effect x s).map Prod.fst

def CasePlan.view (p : CasePlan A) := FunctionResolutionComposition.view p.program p.initial

abbrev CasePlan.Trace (p : CasePlan A) (a : A) (t : p.Storage) :=
  AnnexEvalComposition.Trace p.program p.initial a t

theorem view_iff {p : CasePlan A} {a} :
    (∃ t, p.Trace a t) ↔ p.view = some a := by
  rw [CasePlan.view,view]
  constructor
  · rintro ⟨_,ran⟩
    rw [trace_iff.mp ran]; rfl
  · cases hit : effect p.program p.initial with
    | none => intro err; cases err
    | some z => intro ok; cases ok; exact ⟨_,trace_iff.mpr hit⟩

theorem follows {p : CasePlan A} {k : A → Code p.Storage B} {a : A} {b t}
    (ok : p.view = some a) :
    Trace (p.program.bind k) p.initial b t ↔
      ∃ u, p.Trace a u ∧ Trace (k a) u b t := by
  constructor
  · intro ran
    obtain ⟨x,u,first,last⟩ := bind_iff.mp ran
    have eq := (view_iff (p := p)).mp ⟨_,first⟩
    rw [ok,Option.some.injEq] at eq
    subst x; exact ⟨u,first,last⟩
  · rintro ⟨u,first,last⟩;exact bind_iff.mpr ⟨_,_,first,last⟩

theorem after (x : Code S A) (k : A → Code S B) (s : S) :
    view (x.bind k) s = (effect x s >>= fun r => view (k r.1) r.2) := by
  rw [view,sequence]; cases effect x s <;> rfl

theorem next (x : Code S Unit) (k : Code S B) (s : S) :
    view (x.bind fun _ => k) s = (store x s >>= view k) := by
  rw [view,resume]; cases store x s <;> rfl

theorem peeking {x : Code S A} {v : Option A} {s : S} (ok : effect x s = v.map (fun a => (a,s)))
    (k : A → Code S B) : view (x.bind k) s = (v >>= fun a => view (k a) s) := by
  rw [after,ok]; cases v <;> rfl

theorem accessing {x : Code S A} {v : Option A} {s : S} (ok : effect x s = v.map (fun a => (a,s)))
    (k : A → Code S B) : effect (x.bind k) s = (v >>= fun a => effect (k a) s) := by
  rw [sequence,ok]; cases v <;> rfl

theorem fetching (v : Option A) (k : A → Code S B) (s : S) :
    view (fetch v k) s = (v >>= fun a => view (k a) s) := by cases v <;> rfl

theorem seeing {x : Code S A} {v : Option A} {s : S}
    (ok : effect x s = v.map (fun a => (a,s))) : view x s = v := by
  rw [view,ok]; cases v <;> rfl

theorem some_bind (a : A) (k : A → Option B) : (some a >>= k) = k a := rfl

theorem updated (x : Code S Unit) (s : S) {v : Option S} (ok : store x s = v)
    (y : Code S A) : effect (x.bind fun _ => y) s = (v >>= effect y) := by rw [resume,ok]

end JsProof.Test262.FunctionResolutionComposition
