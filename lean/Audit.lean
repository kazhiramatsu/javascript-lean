import Certificate
import Embedding

/- Fixed public goals. Audit the types and transitive dependencies of the
   rules, independently of the per-snapshot claims in Replay.lean. -/
set_option backward.match.sparseCases false
open JsProof

namespace Gates

variable {p : Program} {s t : State} {c d : Completion} {tr tr' : History}
  {n m : Nat} {f : JsProof.Function} {vs : Args} {ticket : Ticket}

theorem names {xs ys : List String} : xs.Nodup → ys.Nodup →
    included xs ys = true → included ys xs = true →
    xs.Nodup ∧ ys.Nodup ∧ ∀ k, k ∈ xs ↔ k ∈ ys := checkNames
open Embedding in
theorem simulate {x : Int} {e : JsSeed.Expr} {r : JsSeed.Outcome} :
    JsSeed.Eval x e r → ∀ (m : Program) (k : Stack) (calls : History),
      Path m (.eval (env x) (embed e) k calls) (.resume (lift r) k calls) :=
  Embedding.simulate
open Embedding in
theorem m0 (x : Int) (e : JsSeed.Expr) (r : JsSeed.Outcome) :
    JsSeed.Eval x e r ↔ Exec p (.eval (env x) (embed e) [] []) (lift r) [] :=
  iff_exec p x e r
open Embedding in
theorem jscert_and (x : Int) (l r : JsSeed.Expr) (o : JsSeed.Outcome) :
    ShortCircuit.Red (JsSeed.Bridge.get x) JsSeed.Bridge.truth ()
        (.start .andOp l r) (JsSeed.Bridge.lift o) ↔
      Exec p (.eval (env x) (.bin .andOp (embed l) (embed r)) [] []) (lift o) [] :=
  Embedding.jscert_and p x l r o
theorem truncate {a b q : Int} : b ≠ 0 → (Truncated a b q ↔ Int.tdiv a b = q) := truncated_iff
theorem arithmetic {op : Op} {x y : Value} :
    Arithmetic op x y c ↔ calculate op x y = some c := arithmetic_iff
theorem one_step : Step p s t ↔ tick p s = some t := tick_spec
theorem unique_step {u : State} : Step p s t → Step p s u → t = u := step_deterministic
theorem sound : run p n s = .done c tr → Exec p s c tr := JsProof.sound
theorem complete : Exec p s c tr → ∃ k, ∀ fuel ≥ k, run p fuel s = .done c tr := JsProof.complete
theorem monotone : run p n s = .done c tr → n ≤ m → run p m s = .done c tr := run_mono
theorem deterministic : Exec p s c tr → Exec p s d tr' → c = d ∧ tr = tr' :=
  JsProof.deterministic
theorem prefixes : Path p s t → Exec p s c tr → Exec p t c tr := prefix_exec
theorem history {call : Invocation} : Path p s t → call ∈ s.history → call ∈ t.history :=
  history_mono
theorem calls : Exec p s c tr → AllAllowed p tr → CallsRespect p s := respect_prefixes

variable {W W' : Type} {h : Host W} {h' : Host W'} {w u : W} {w' u' : W'}
  {ev ev' : List String}
theorem isolation : Reach p h s w t u ev → u = w ∧ ev = [] := JsProof.isolation
theorem reproduce : Exec p s c tr → ∀ (host : Host W) (initial : W),
    Reach p host s initial (.resume c [] tr) initial [] := JsProof.reproduce
theorem independence :
    Reach p h s w (.resume c [] tr) u ev → Reach p h' s w' (.resume d [] tr') u' ev' →
      c = d ∧ tr = tr' := JsProof.independence
theorem post_unique : expected f vs = some c → expected f vs = some d → c = d := unique_post
theorem refute : Counterexample p f vs c → ¬ Valid p f := JsProof.refute
theorem inputs {types : List Kind} {k : Args → Prop} :
    ForInputs types k → vs.map Value.kind = types → k vs := forInputs_elim
theorem certify :
    Matches f ticket → Admits f ticket.sample → ForInputs f.domain (CheckAt p f ticket) →
      WitnessOK p f ticket → Claim p f ticket := JsProof.certify
theorem file_verdict {file src spec : String} {ts : List Ticket} :
    FromSource file src spec ts → (Verified file src spec ↔ allProved ts = true) := file_iff

end Gates

#print axioms Gates.names
#print axioms Gates.simulate
#print axioms Gates.m0
#print axioms Gates.jscert_and
#print axioms Gates.truncate
#print axioms Gates.arithmetic
#print axioms Gates.one_step
#print axioms Gates.unique_step
#print axioms Gates.sound
#print axioms Gates.complete
#print axioms Gates.monotone
#print axioms Gates.deterministic
#print axioms Gates.prefixes
#print axioms Gates.history
#print axioms Gates.calls
#print axioms Gates.isolation
#print axioms Gates.reproduce
#print axioms Gates.independence
#print axioms Gates.post_unique
#print axioms Gates.refute
#print axioms Gates.inputs
#print axioms Gates.certify
#print axioms Gates.file_verdict
