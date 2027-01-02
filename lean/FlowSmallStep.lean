import FlowDepth
import FlowVisit
import FlowMachine

/-!
An interpreter for deterministic transition systems. Its state is the
actual source configuration, including any control stack. Each request
visits the current configuration. A terminal configuration is accepted
only by the supplied predicate. An absent transition at any other state
blocks the interpreter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow

structure SmallStep (S : Type) where
  final : S → Bool
  advance : S → Option S

end JsProof.Flow
namespace JsProof.Flow.SmallStep

open Conditions
variable {S : Type} {model : SmallStep S} {s t u v : S} {i j n : Nat}

def next (model : SmallStep S) (s : S) : Plan S Unit Unit Unit :=
  if model.final s then .done ()
  else match model.advance s with
    | none => .blocked "no applicable transition"
    | some t => .write t (.send ())

def machine (model : SmallStep S) : System S Unit Unit :=
  plain fun _ => .read model.next

abbrev start (S : Type) : Plan S Unit Unit Unit := .send ()

structure Edge (model : SmallStep S) (s t : S) : Prop where
  active : model.final s = false
  advanced : model.advance s = some t

inductive Path (model : SmallStep S) : S → S → Nat → Prop where
  | here {s : S} : Path model s s 0
  | next {s t u : S} {n : Nat} : Edge model s t → Path model t u n → Path model s u (n+1)

theorem Edge.unique (left : model.Edge s t) (right : model.Edge s u) : t = u :=
  Option.some.inj (left.advanced.symm.trans right.advanced)

theorem Edge.step (edge : model.Edge s t) : model.next s = .write t (.send ()) := by
  rw [next,edge.active,edge.advanced]
  rfl

theorem stop (final : model.final s = true) : model.next s = .done () := by
  rw [next,final]
  rfl

theorem blocked (active : model.final s = false) (stuck : model.advance s = none) :
    model.next s = .blocked "no applicable transition" := by
  rw [next,active,stuck]
  rfl

theorem Path.append (a : model.Path s t i) (b : model.Path t u j) : model.Path s u (i+j) := by
  induction a with
  | here => rw [Nat.zero_add]; exact b
  | next edge _ ih => rw [Nat.succ_add]; exact .next edge (ih b)

theorem split : model.Path s u (i+j) ↔ ∃ t, model.Path s t i ∧ model.Path t u j := by
  refine ⟨?_,fun ⟨_,a,b⟩ => a.append b⟩
  induction i generalizing s with
  | zero => rw [Nat.zero_add]; exact fun p => ⟨_,.here,p⟩
  | succ i ih =>
    rw [Nat.succ_add]
    intro path
    cases path with
    | next edge tail =>
      obtain ⟨_,a,b⟩ := ih tail
      exact ⟨_,.next edge a,b⟩

theorem Path.unique (a : model.Path s t i) (b : model.Path s u i) : t = u := by
  induction a generalizing u with
  | here => cases b; rfl
  | next edge _ ih =>
    cases b with
    | next other rest =>
      cases edge.unique other
      exact ih rest

theorem Path.depth (path : model.Path s t n) (final : model.final t = true) :
    Depth model.machine (start S) s () t (n+1) := by
  induction path with
  | here =>
    apply Depth.send trivial
    apply Depth.read
    rw [stop final]
    exact Depth.done
  | next edge _ ih =>
    apply Depth.send trivial
    apply Depth.read
    rw [edge.step]
    exact Depth.write (ih final)

end JsProof.Flow.SmallStep
