import JPreservationSeriesPlan

/-! The suffix of an abrupt prefix is never evaluated. A different
    obstruction is a required statement that has no finite derivation.
    Appending further well-formed statements cannot hide either case. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Series
open Concrete Total Window Control Sequence
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {e : ExtProg} {out : Out} {strict : Bool}
  {xs ys : List T} {p s c v t r u q : T}


def SyntaxOK (xs : List T) := ∀ p ∈ xs, Source .t_stat p ∧ Has .t_stat p

structure Stalled (cfg : Input) (st : St) (cx : Ctx) (xs : List T) : Prop where
  entries : Entries xs
  excludes : ∀ {e : ExtProg} {out : Out} {strict : Bool},
    e.val = top strict xs → ¬Execution.Derives cfg (.prog st cx e out)

theorem Plan.first (h : Effect cfg st.val cx.val p t r) : Plan cfg st cx [p] t r := by
  have head : Plan cfg st cx [] st.val (result "normal") := .begin h.state h.context
  have got := head.push (.evaluate (.inl rfl) h)
  rw [empty_fill h.result] at got
  exact got

theorem Plan.next (h : Plan cfg st cx xs t (result "normal" v)) (old : Saved t v)
    (eff : Effect cfg t cx.val p u q) :
    Plan cfg st cx (xs ++ [p]) u (fill v q) :=
  h.push (.evaluate old eff)

theorem Plan.keeps (h : Plan cfg st cx xs t (result "normal" v)) (old : Saved t v)
    (eff : Effect cfg t cx.val p u (result "normal")) :
    Plan cfg st cx (xs ++ [p]) u (result "normal" v) := by
  have step := h.next old eff
  rw [filled (old.later eff.frame)] at step
  exact step

theorem Plan.throwing (h : Plan cfg st cx xs t (result "normal" v)) (old : Saved t v)
    (eff : Effect cfg t cx.val p u (result "throw" q)) :
    Plan cfg st cx (xs ++ [p]) u (result "throw" q) := by
  have step := h.next old eff
  rw [if_throw eff.result rfl] at step
  exact step

theorem Plan.skip (h : Plan cfg st cx xs t r) (exit : Abrupt r) (tail : SyntaxOK ys) :
    Plan cfg st cx (xs ++ ys) t r := by
  induction ys generalizing xs with
  | nil => simpa only [List.append_nil] using h
  | cons y ys ih =>
    obtain ⟨src,typed⟩ := tail y (.head _)
    have rest : SyntaxOK ys := fun a mem => tail a (.tail _ mem)
    exact (List.append_assoc xs [y] ys) ▸ ih (h.push (.skip exit src typed)) rest

theorem Plan.stalls (h : Plan cfg st cx xs t (result "normal" v)) (old : Saved t v)
    (source : Source .t_stat p) (typed : Has .t_stat p)
    (never : ∀ z, ¬Runs cfg t cx.val p z) : Stalled cfg st cx (xs ++ [p]) := by
  refine ⟨h.entries.push source typed,?_⟩
  intro e out strict code run
  obtain ⟨prior,last,head,final,tail⟩ := decompose h.entries run code
  have seen := h.force head (h.entries.spelling strict)
  have next : (F.prog_1_2 prior last).val = .node "prog_1" [normalOut t v,element p] := by
    change op {} "prog_1" [prior.val,last.val] = _
    rw [seen,final]
    exact node_eq r442 (both_ok (Outcome.clean
      (.terminated h.asBlock.effect.final h.asBlock.effect.result)) (elem_source source).clean)
  obtain ⟨mid,_,_,_,body,_⟩ := across h.asBlock.effect.final old tail next
  exact never mid.val body

theorem Stalled.push (h : Stalled cfg st cx xs) (source : Source .t_stat p)
    (typed : Has .t_stat p) : Stalled cfg st cx (xs ++ [p]) := by
  refine ⟨h.entries.push source typed,?_⟩
  intro e out strict code run
  obtain ⟨prior,_,head,_⟩ := decompose h.entries run code
  exact h.excludes (h.entries.spelling strict) head

theorem Stalled.append (h : Stalled cfg st cx xs) (tail : SyntaxOK ys) :
    Stalled cfg st cx (xs ++ ys) := by
  induction ys generalizing xs with
  | nil => simpa only [List.append_nil] using h
  | cons y ys ih =>
    obtain ⟨src,typed⟩ := tail y (.head _)
    have rest : SyntaxOK ys := fun a mem => tail a (.tail _ mem)
    exact (List.append_assoc xs [y] ys) ▸ ih (h.push src typed) rest

end JsProof.JSCert.Typed.Invariant.Script.Series
