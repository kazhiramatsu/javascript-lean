import ValueBridgeRoundtrip
import ValueModel

/- Instantiate the generic two-machine correspondence with the M2 value
   domain. Successful translation requires agreement even in skipped arms. -/
set_option backward.match.sparseCases false

namespace JsProof.Values.Bridge

def embed : Value → Datum
  | .big z => .big z
  | .boolean b => .flag b

theorem embed_truth (v : Value) : (embed v).truth = v.truth := by cases v <;> rfl

theorem embed_out (v : Value) : (embed v).out = (observe v).map embed := by cases v <;> rfl

private def project : Datum → Value
  | .big z => .big z
  | .flag b => .boolean b
  | _ => .boolean false

private theorem retract (o : Output Value) : (o.map embed).map project = o := by
  cases o with
  | ret v _ _ => cases v <;> rfl
  | _ => rfl

private def unshared (_ : Atom) : Output Value := .typeError

variable {tree : Tree Atom} {e : Expr} {name : String} {pos : Nat}

theorem eval_embed (input : Value) (h : lower (atomExpr name pos) tree = some e) :
    (concrete (embed input)).eval tree = ((withInput input unshared).eval tree).map embed := by
  refine Interpreter.map_eval embed ?_ rfl (lower_all h)
  intro a ok
  cases a with
  | input => exact embed_out input
  | lit v => cases v <;> first | rfl | cases ok
  | _ => cases ok

theorem exec_embed {p : Program} {ρ : Env} {input v : Value} {tr : History}
    (bound : ρ.lookup name = some input) (h : lower (atomExpr name pos) tree = some e) :
    JsProof.Exec p (.eval ρ e [] tr) (.ret v) tr ↔
      Exec (concrete (embed input)) tree (embed v).out := by
  rw [input_iff bound h unshared, exec_iff, exec_iff, eval_embed input h, embed_out v]
  exact ⟨fun eq => congrArg (Output.map embed) eq, fun eq => by
    have back := congrArg (Output.map project) eq
    rw [retract, retract] at back
    exact back⟩

theorem symbolic_embed {p : Program} {ρ : Env} {input v : Value} {tr : History}
    (bound : ρ.lookup name = some input) (h : lower (atomExpr name pos) tree = some e)
    (ok : tree.all Atom.supported = true) :
    JsProof.Exec p (.eval ρ e [] tr) (.ret v) tr ↔
      ((symbolic (embed input).shape).eval tree).map (Projection.apply (embed input)) =
        (embed v).out :=
  (exec_embed bound h).trans (exec_exact _ ok _)

end JsProof.Values.Bridge
