import JPreservationSeriesExecution

/-!
The result value remembered by ES5 statement lists can be carried
through an entire planned suffix. The invariant on saved values is
essential for references, which the statement-list rules do not save.
Compare JsPrettyRules.v red_prog_2 and red_stat_block_2_*.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Series
open Concrete Total Window Control Sequence
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {e : ExtProg} {out : Out} {strict : Bool}
  {xs ys : List T} {p s c v t r u q : T}

variable {w : T} {mid : St}

theorem full_after (newer : Value s w) (rOK : Result t r) :
    fill v (fill w r) = fill w r := by
  have nonempty : (w == emptyRV) = false := by
    cases eq : w == emptyRV with
    | false => rfl
    | true =>
      obtain ⟨_,rfl⟩ := newer.raw
      have wrong := (T.beq_iff _ _).mp eq
      cases wrong
  unfold fill
  by_cases h : (r.atN 1 == emptyRV) = true
  · rw [ite_eq_left h]
    cases rOK <;> exact ite_eq_right (fun bad => Bool.noConfusion (nonempty.symm.trans bad))
  · rw [ite_eq_right h,ite_eq_right h]

theorem abrupt_after (rOK : Result t r) (exit : Abrupt r) : Abrupt (fill v r) := by
  unfold fill
  split
  · cases rOK <;> exact exit
  · exact exit

theorem remember (last : Last cfg t c r p u q) (prior : Saved t v) (rOK : Result t r) :
    Last cfg t c (fill v r) p u (fill v q) := by
  cases last with
  | evaluate saved eff =>
    rcases saved with rfl | newer
    · rw [filled prior,empty_fill eff.result]
      exact .evaluate prior eff
    · rw [unchanged newer,full_after newer eff.result]
      exact .evaluate (.inr newer) eff
  | skip exit src typed => exact .skip (abrupt_after rOK exit) src typed

theorem Plan.append (front : Plan cfg st cx xs mid.val (result "normal" v))
    (prior : Saved mid.val v) (back : Plan cfg mid cx ys u q) :
    Plan cfg st cx (xs ++ ys) u (fill v q) := by
  induction back with
  | begin =>
    rw [List.append_nil,filled prior]
    exact front
  | push before last ih =>
    rw [← List.append_assoc]
    have h := before.asBlock.effect
    exact ih.push (remember last (prior.later h.frame) h.result)

theorem Plan.each (h : Plan cfg st cx xs t r) : SyntaxOK xs := by
  induction h with
  | begin => intro _ bad; cases bad
  | push _ last ih =>
    intro a member
    rcases List.mem_append.mp member with mem | final
    · exact ih a mem
    · rw [List.mem_singleton.mp final]
      exact ⟨last.source,last.typed⟩

theorem Entries.extend (h : Entries xs) (tail : SyntaxOK ys) : Entries (xs ++ ys) := by
  induction ys generalizing xs with
  | nil => simpa only [List.append_nil] using h
  | cons y ys ih =>
    obtain ⟨src,typed⟩ := tail y (.head _)
    have rest : SyntaxOK ys := fun a mem => tail a (.tail _ mem)
    exact (List.append_assoc xs [y] ys) ▸ ih (h.push src typed) rest

theorem Alignment.append {a b : List T} (left : Alignment strict a xs)
    (right : Alignment strict b ys) (src : SyntaxOK b) :
    Alignment strict (a ++ b) (xs ++ ys) := by
  refine ⟨left.entries.extend src,?_,?_⟩
  · unfold adjust
    rw [List.map_append]
    change adjust strict a ++ adjust strict b = _
    rw [left.annotation,right.annotation]
  · intro z member
    exact (List.mem_append.mp member).elim (left.noVars z) (right.noVars z)

end JsProof.JSCert.Typed.Invariant.Script.Series
