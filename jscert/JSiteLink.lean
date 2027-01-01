import JSiteRep
import JPreservation

/-!
Representation facts derived from the heap-aware judgment invariants.
No premise postulates success of the operation at a call site.
-/
namespace JsProof.JSCert.Typed.SiteModel
open Concrete Total Total.Heap Invariant
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.match.sparseCases false

variable {s x c : T} {a : Ty}

private theorem inert {s k xs}
    (plain : s = Ty.t_state ∨ s = .t_execution_ctx ∨ s = .t_ref ∨ s = .t_res)
    (dispatch : route k (List.length xs) ≠ some (k, xs.length, "node"))
    (ok : (T.node k xs).ok = true) (shape : Form s (.node k xs)) :
    Rep s (.node k xs) := by
  apply rep_iff.mpr
  refine ⟨ok, shape, ?_⟩
  intro a v edge
  rcases plain with rfl | rfl | rfl | rfl <;> cases edge <;> contradiction

theorem state_rep (h : StateOK s) : Rep .t_state s := by
  have ok := h.clean
  obtain ⟨n, alloc⟩ := h.allocation
  obtain ⟨m, e, rfl⟩ := alloc.layout
  exact inert (.inl rfl) (by decide +kernel : route "state" 3 ≠ some ("state", 3, "node"))
    ok ⟨m, e, n, rfl⟩

theorem context_rep (h : Invariant.Context s c) (hs : StateOK s) : Rep .t_execution_ctx c := by
  have ok := h.clean hs
  cases h
  exact inert (.inr (.inl rfl)) (by decide +kernel : route "ctx" 4 ≠ some ("ctx", 4, "node"))
    ok ⟨rfl,rfl⟩

theorem reference_rep (h : Invariant.Reference s x) (hs : StateOK s) : Rep .t_ref x := by
  have ok := h.clean hs
  have tag : route "ref" 3 ≠ some ("ref", 3, "node") := by decide +kernel
  cases h <;> exact inert (.inr (.inr (.inl rfl))) tag ok ⟨rfl,rfl⟩

theorem result_rep (h : Invariant.Result s x) (hs : StateOK s) : Rep .t_res x := by
  have ok := h.clean hs
  have tag : route "res" 3 ≠ some ("res", 3, "node") := by decide +kernel
  cases h <;> exact inert (.inr (.inr (.inr rfl))) tag ok ⟨rfl,rfl⟩

theorem value_rep (h : Invariant.Value s x) : Rep .t_value x := by
  obtain ⟨v,rfl⟩ := h.raw
  exact Rep.value v

theorem name_rep (h : Invariant.Name x) : Rep .t_string x := by
  obtain ⟨u,rfl,_⟩ := h
  apply rep_iff.mpr
  refine ⟨by simp [units,T.ok], ⟨u,rfl⟩, ?_⟩
  intro _ _ e
  cases e

theorem initial_rep : Rep .t_state F.state_initial_0.val :=
  state_rep initial_typed_state

theorem initial_context_rep (b : E .t_bool) (v : Bool) (h : b.val = flag v) :
    Rep .t_execution_ctx (F.execution_ctx_initial_1 b).val :=
  context_rep (initial_typed_context h) initial_typed_state

theorem at_entry {p : T} (h : Invariant.At s c a p) :
    Rep .t_state s ∧ Rep .t_execution_ctx c ∧ p.ok = true :=
  ⟨state_rep h.state, context_rep h.context h.state, h.cleanCode⟩

private theorem no_node {k : String} {n : Nat}
    (computed : route k n = some (k,n,"compute")) :
    route k n ≠ some (k,n,"node") := by
  simp [computed]

theorem outcome_rep (h : Invariant.Outcome x) : Rep .t_out x := by
  have ok := h.clean
  cases h with
  | diverged =>
    apply rep_iff.mpr
    refine ⟨ok, Or.inl rfl, ?_⟩
    intro _ _ e
    unfold atom at e
    generalize hk : "out_div" = k at e
    cases e with
    | operand _ _ _ _ _ atIdx => simp at atIdx
  | terminated hs hr =>
    apply rep_iff.mpr
    refine ⟨ok, Or.inr ⟨rfl, rfl⟩, ?_⟩
    intro _ _ e
    cases e with
    | operand _ _ r => exact False.elim (no_node r379 r)
    | outState => exact state_rep hs
    | outResult => exact result_rep hr hs

private theorem pair_sig {a b : Ty} {ts : List Ty}
    (h : Signature "," ts (.pair a b)) : ts = [a,b] := by
  generalize hk : "," = k at h
  cases h <;> rename_i sig <;> cases sig <;> first | rfl | contradiction

theorem pair_rep {a b : Ty} {x y : T} (l : Rep a x) (r : Rep b y) :
    Rep (.pair a b) (pair x y) := by
  apply rep_iff.mpr
  refine ⟨by simp [pair,T.ok,l.clean,r.clean], ⟨rfl,rfl⟩, ?_⟩
  intro t v e
  cases e with
  | first => exact l
  | second => exact r
  | @operand _ ts s _ _ _ _ i sig view _ _ ty val =>
    cases view
    rw [pair_sig sig] at ty
    match i with
    | 0 => simp at ty val; cases ty; cases val; exact l
    | 1 => simp at ty val; cases ty; cases val; exact r
    | n + 2 => simp at ty

theorem list_rep {a : Ty} {xs : List T} (all : ∀ v ∈ xs, Rep a v) :
    Rep (.seq a) (ls xs) := by
  apply rep_iff.mpr
  refine ⟨?_, ⟨xs, rfl⟩, ?_⟩
  · simp only [ls,T.ok,List.all_eq_true]
    exact fun v hit => (all v hit).clean
  intro _ _ e
  cases e with
  | item hx => exact all _ hx
  | operand sig view _ _ _ _ =>
    cases view
    generalize hk : "list" = k at sig
    cases sig <;> rename_i f <;> cases f <;> contradiction

theorem answer_rep (h : Invariant.Answer s a x) (hs : StateOK s) : Rep a x := by
  cases h with
  | value v => exact value_rep v
  | reference ref => exact reference_rep ref hs
  | integer z => exact Rep.int z
  | string n => exact name_rep n
  | descriptor =>
    apply rep_iff.mpr
    refine ⟨by simp [T.ok], ⟨_,rfl⟩, ?_⟩
    intro _ _ e
    cases e
  | missing =>
    apply rep_iff.mpr
    refine ⟨goodAtom _, trivial, ?_⟩
    intro _ _ e
    cases e with
    | operand _ _ _ _ _ atIdx => simp at atIdx
  | own =>
    apply rep_iff.mpr
    refine ⟨by simp [T.ok], trivial, ?_⟩
    intro _ _ e
    cases e
  | pair x y => exact pair_rep (value_rep x) (value_rep y)
  | list all => exact list_rep fun v hit => value_rep (all v hit)

theorem reply_rep (h : Invariant.Reply a x) : Rep (.reply a) x := by
  have ok := h.clean
  cases h with
  | returned hs answer =>
    apply rep_iff.mpr
    refine ⟨ok, Or.inr ⟨rfl,rfl⟩, ?_⟩
    intro _ _ e
    generalize hk : "specret_val" = k at e
    cases e with
    | operand _ _ r => subst k; exact False.elim (no_node r903 r)
    | retState => exact state_rep hs
    | retValue => exact answer_rep answer hs
  | abrupt outcome _ =>
    apply rep_iff.mpr
    refine ⟨ok, Or.inl ⟨rfl,rfl⟩, ?_⟩
    intro _ _ e
    generalize hk : "specret_out" = k at e
    cases e with
    | operand _ _ r =>
      subst k
      have h : route "specret_out" 1 ≠ some ("specret_out",1,"node") := by decide +kernel
      exact False.elim (h r)
    | abrupt => exact outcome_rep outcome

def OutputRep : Judgment → Prop
  | .javascript _ o | .prog _ _ _ o | .stat _ _ _ o | .expr _ _ _ o => Rep .t_out o.val
  | @Judgment.spec t _ _ _ o => Rep (.reply t) o.val

theorem output_rep {j : Judgment} (h : OutputOK j) : OutputRep j := by
  cases j with
  | javascript | prog | stat | expr => exact outcome_rep h.2
  | spec => exact reply_rep h.2

end JsProof.JSCert.Typed.SiteModel
