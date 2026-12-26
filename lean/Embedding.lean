import Bridge
import Correspondence

/- Every M0 derivation embeds into the new machine, including the order
   of evaluation and the propagation of an abrupt completion. This is an
   embedding of the Lean AST, independent of either source parser. -/
set_option backward.match.sparseCases false
namespace JsProof.Embedding

def embed : JsSeed.Expr → Expr
  | .input => .var "x" 0
  | .lit i => .lit (.big i)
  | .andThen l r => .bin .andOp (embed l) (embed r)
  | .divide l r => .bin .div (embed l) (embed r)

def lift : JsSeed.Outcome → Completion
  | .value v => .ret (.big v)
  | .rangeError => .rangeError

def env (x : Int) : Env := [("x", .big x)]

private theorem trans (a : Path p s t) (b : Path p t u) : Path p s u := by
  induction a with
  | refl => exact b
  | more step _ rest => exact .more step (rest b)

theorem simulate {x : Int} {e : JsSeed.Expr} {r : JsSeed.Outcome}
    (h : JsSeed.Eval x e r) (p : Program) (k : Stack) (tr : History) :
    Path p (.eval (env x) (embed e) k tr) (.resume (lift r) k tr) := by
  induction h generalizing k with
  | input => exact .more (.var rfl) .refl
  | lit => exact .more .lit .refl
  | andFail _ left => exact .more .bin (trans (left _) (.more .abrupt .refl))
  | skip _ left => exact .more .bin (trans (left _) (.more (.andSkip rfl) .refl))
  | proceed _ ne _ left right =>
    exact .more .bin (trans (left _) (.more (.andNext (decide_eq_true ne)) (right k)))
  | leftFail _ left => exact .more .bin (trans (left _) (.more .abrupt .refl))
  | rightFail _ _ left right =>
    exact .more .bin (trans (left _) (.more (.strict rfl)
      (trans (right _) (.more .abrupt .refl))))
  | zero _ _ left right =>
    exact .more .bin (trans (left _) (.more (.strict rfl)
      (trans (right _) (.more (.apply .zero) .refl))))
  | quotient _ _ ne left right =>
    exact .more .bin (trans (left _) (.more (.strict rfl)
      (trans (right _) (.more (.apply (.div ne ((truncated_iff ne).mpr rfl))) .refl))))

theorem iff_exec (p : Program) (x : Int) (e : JsSeed.Expr) (r : JsSeed.Outcome) :
    JsSeed.Eval x e r ↔ Exec p (.eval (env x) (embed e) [] []) (lift r) [] := by
  constructor
  · intro h; exact simulate h p [] []
  · intro h
    have eval := JsSeed.sound x e
    have eq := (deterministic (simulate eval p [] []) h).1
    have same : JsSeed.run x e = r := by
      cases hx : JsSeed.run x e <;> cases r <;> simp_all [lift]
    exact same ▸ eval

theorem jscert_and (p : Program) (x : Int) (l r : JsSeed.Expr) (o : JsSeed.Outcome) :
    ShortCircuit.Red (JsSeed.Bridge.get x) JsSeed.Bridge.truth ()
        (.start .andOp l r) (JsSeed.Bridge.lift o) ↔
      Exec p (.eval (env x) (.bin .andOp (embed l) (embed r)) [] []) (lift o) [] :=
  (JsSeed.Bridge.and_iff x l r o).trans (iff_exec p x (.andThen l r) o)

end JsProof.Embedding
