import Test262DecoratorGroupsPlan

/-!
A complete preparation can be inverted into the individual left-to-right
evaluation steps. The application order then follows for arbitrary lists
and retains repetitions. No finite list of expected names is consulted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DecoratorGroups
open JsProof.Objects
open JsProof.Values (Datum Text)
open Classes (Store)

theorem prepare_iff {p f v} : prepare p = some (f,v) ↔ Prepared p f v := by
  refine ⟨?_,Prepared.run⟩
  intro ok
  cases p with
  | top p expr ds =>
    rw [prepare] at ok
    obtain ⟨w,h,k⟩ := bind_some.mp ok
    obtain ⟨⟨d,t⟩,ev,r⟩ := bind_some.mp k
    dsimp only at r
    cases a : newClass t false with
    | mk cls u =>
      rw [a] at r
      cases r
      exact .top h (evaluate_iff.mp ev) a
  | inner ns expr ds =>
    rw [prepare] at ok
    cases a : newClass empty false with
    | mk cls t =>
      rw [a] at ok
      obtain ⟨u,h,k⟩ := bind_some.mp ok
      obtain ⟨⟨d,z⟩,ev,r⟩ := bind_some.mp k
      dsimp only at r
      cases b : newClass z true with
      | mk l q =>
        rw [b] at r
        cases r
        exact .inner a h (evaluate_iff.mp ev) b
  | accessors expr ns =>
    rw [prepare] at ok
    cases a : newClass empty false with
    | mk cls t =>
      rw [a] at ok
      dsimp only at ok
      cases b : captureAuto cls t ns with
      | mk actions u =>
        rw [b] at ok
        obtain ⟨_,defined,r⟩ := bind_some.mp ok
        cases r
        exact .accessors a b defined
  | elements p a b c d =>
    rw [prepare] at ok
    obtain ⟨w,h,k⟩ := bind_some.mp ok
    cases init : newClass w false with
    | mk cls t =>
      rw [init] at k
      dsimp only at k
      rw [prepareElements] at k
      obtain ⟨⟨ia,m⟩,evA,kt⟩ := bind_some.mp k
      dsimp only at kt
      cases allocM : m.allocate methodObject with
      | mk i u =>
        rw [allocM] at kt
        obtain ⟨⟨sb,n⟩,evB,kb⟩ := bind_some.mp kt
        dsimp only at kb
        cases allocS : n.allocate methodObject with
        | mk s r =>
          rw [allocS] at kb
          obtain ⟨⟨ic,x⟩,evC,kc⟩ := bind_some.mp kb
          obtain ⟨⟨sd,y⟩,evD,last⟩ := bind_some.mp kc
          cases last
          exact .elements h init (evaluate_iff.mp evA) allocM (evaluate_iff.mp evB) allocS
            (evaluate_iff.mp evC) (evaluate_iff.mp evD)

def Program.applications : Program → List Expr
  | .top _ _ ds | .inner _ _ ds => ds.reverse
  | .elements _ a b c d => b.reverse ++ (a.reverse ++ (d.reverse ++ c.reverse))
  | .accessors .. => []

theorem labels_of_log (b : Batch) (bs : List Batch) :
    (logFor (b::bs)).map expressionOf =
      (b.ds.map Saved.expr).reverse ++ (logFor bs).map expressionOf := by
  rw [logFor,List.map_append,Batch.calls,List.map_map]
  change b.ds.reverse.map Saved.expr ++ _ = _
  rw [List.map_reverse]

theorem last_log (b : Batch) :
    (logFor [b]).map expressionOf = (b.ds.map Saved.expr).reverse := by
  rw [labels_of_log]
  exact List.append_nil _

theorem Prepared.sequence (ok : Prepared p f v)
    (calls : Processed f.outer v f.batches history t) :
    history.map expressionOf = p.applications := by
  rw [calls.trace]
  cases ok with
  | top _ ev _ =>
    rw [classFrame,last_log]
    exact congrArg List.reverse ev.order
  | inner _ _ ev _ =>
    rw [localFrame,last_log]
    exact congrArg List.reverse ev.order
  | accessors => rfl
  | elements _ _ a _ b _ c d =>
    rw [methods,labels_of_log,labels_of_log,labels_of_log,last_log]
    dsimp only
    rw [a.order,b.order,c.order,d.order]
    rfl

end JsProof.Test262.DecoratorGroups
