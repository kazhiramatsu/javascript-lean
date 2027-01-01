import JPreservationSwitchEntry

/-! Common tuple shape facts for switches with a default arm. -/
namespace JsProof.JSCert.Typed.Invariant.Switch.Defaults
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {p : Ext} {o u : Out}
variable {e : Key} {x y : Val} {a : Body} {q : Rows} {m : Saved} {prior : Out}
variable {r : T} {v w : Saved} {d : Body} {tail : Rows}

theorem six {a b c d e f : T} (ha : a.ok = true) (hb : b.ok = true)
    (hc : c.ok = true) (hd : d.ok = true) (he : e.ok = true) (hf : f.ok = true) :
    [a,b,c,d,e,f].all T.ok = true :=
  Bool.and_eq_true_iff.mpr ⟨ha,Catch.five_ok hb hc hd he hf⟩

theorem seven {a b c d e f g : T} (ha : a.ok = true) (hb : b.ok = true)
    (hc : c.ok = true) (hd : d.ok = true) (he : e.ok = true) (hf : f.ok = true)
    (hg : g.ok = true) :
    [a,b,c,d,e,f,g].all T.ok = true :=
  Bool.and_eq_true_iff.mpr ⟨ha,six hb hc hd he hf hg⟩

theorem noRows : (@F.nil_0 .t_switchclause).val.ok = true :=
  nil_rows.symm ▸ (Source.nil (a := .t_switchclause)).clean

end JsProof.JSCert.Typed.Invariant.Switch.Defaults
