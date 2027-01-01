import JPreservationControl
import JPreservationWitness

/-!
Invert the *actual* statement judgments. Raw observations use all four
registers and retain both the origin and the concrete post-store.
-/
namespace JsProof.JSCert.Typed.Invariant.Control
open Concrete Total Window
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

abbrev St := E .t_state
abbrev Ctx := E .t_execution_ctx
abbrev Stmt := E .t_stat
abbrev Ext := E .t_ext_stat
abbrev Out := E .t_out

variable {cfg : Input} {s : St} {c : Ctx} {e : Ext} {o : Out} {k : String}
         {v x y z t r q : T} {xs : List T}

theorem reveal (h : Execution.Derives cfg (.stat s c e o))
    (form : e.val = .node k xs) (nonempty : k ≠ "") :
    Bypass e o ∨ Clause cfg (tag k) s c e o := by
  rcases inspect h with skip | failed | rule
  · exact .inl skip
  · rw [form] at failed
    exact False.elim (nonempty failed)
  · rw [form] at rule
    exact .inr rule

theorem Bypass.extract (b : Bypass e o) : outAt e.val = present o.val := by
  have test : op {} "abort" [o.val] = yes := b.abrupt
  have ok := single_arg (k := "abort") (v := o.val)
    (by rw [test]; exact Primitive.clean (.boolean true))
  have guard : op {} "out_of_ext_stat" [e.val] = op {} "Some" [o.val] :=
    congrArg Subtype.val b.identifies
  rw [node_eq r70 (single_ok ok)] at guard
  have run : op {} "out_of_ext_stat" [e.val] = outAt e.val :=
    compute_eq r378 (node_inputs guard) rfl
  exact run.symm.trans guard

theorem Bypass.invalid (b : Bypass e o) (none : outAt e.val = absent) : False :=
  (by decide : ("Some" : String) ≠ "None") (T.node.inj (b.extract.symm.trans none)).1

theorem Bypass.selected (b : Bypass e o) (seen : outAt e.val = present v) : o.val = v :=
  singleton (T.node.inj (b.extract.symm.trans seen)).2

theorem Bypass.must_visit (b : Bypass e o)
    (form : e.val = .node "stat_try_1" [done t r,x,y]) : False := by
  apply b.allowed
  rw [form]
  exact .inl ⟨rfl,rfl⟩

theorem single_present {v x : T} (h : op {} "Some" [v] = present x) : v = x :=
  singleton (unwrap r70 h).2

theorem none_ne_some {x : T} (h : op {} "None" [] = present x) : False :=
  (by decide : ("None" : String) ≠ "Some") (unwrap r69 h).1

theorem some_ne_none {v : T} (h : op {} "Some" [v] = absent) : False :=
  (by decide : ("Some" : String) ≠ "None") (unwrap r70 h).1

theorem triple {x' y' z' : T} (e : [x,y,z] = [x',y',z']) :
    x = x' ∧ y = y' ∧ z = z' :=
  ⟨(List.cons.inj e).1,pair_args (List.cons.inj e).2⟩

theorem unroll_done (h : op {} "out_ter" [x,y] = done t r) :
    x = t ∧ normal y = r ∧ y.ok = true := by
  have ok := node_inputs h
  have eval : op {} "out_ter" [x,y] = done x (normal y) :=
    compute_eq r379 ok rfl
  have parts := pair_args (T.node.inj (eval.symm.trans h)).2
  exact ⟨parts.1,parts.2,by simpa using (Bool.and_eq_true_iff.mp ok).2⟩

theorem normalized_emit (hs : StateOK t) (ok : x.ok = true) :
    op {} "out_ter" [t,x] = done t (normal x) :=
  compute_eq r379 (both_ok hs.clean ok) rfl

def Runs (cfg : Input) (s c e o : T) :=
  ∃ (st : St) (cx : Ctx) (p : Ext) (out : Out),
    st.val = s ∧ cx.val = c ∧ p.val = e ∧ out.val = o ∧
    Execution.Derives cfg (.stat st cx p out)

theorem run (h : Execution.Derives cfg (.stat s c e o)) : Runs cfg s.val c.val e.val o.val :=
  ⟨s,c,e,o,rfl,rfl,rfl,rfl,h⟩

theorem Runs.project {u : T} (h : Runs cfg s.val c.val e.val u) :
    ∃ out : Out, out.val = u ∧ Execution.Derives cfg (.stat s c e out) := by
  obtain ⟨st,cx,p,out,a,b,d,z,derivation⟩ := h
  cases (Subtype.ext a : st = s)
  cases (Subtype.ext b : cx = c)
  cases (Subtype.ext d : p = e)
  exact ⟨out,z,derivation⟩

theorem Runs.typed (h : Runs cfg s.val c.val e.val o.val) :
    Execution.Derives cfg (.stat s c e o) := by
  obtain ⟨out,same,proof⟩ := h.project
  exact (Subtype.ext same : out = o) ▸ proof

theorem Runs.adjust {st cx term out : T} (h : Execution.Derives cfg (.stat s c e o))
    (entry : s.val = st) (ctx : c.val = cx) (code : e.val = term) (post : o.val = out) :
    Runs cfg st cx term out := ⟨s,c,e,o,entry,ctx,code,post,h⟩

def terminal (s : St) (r : T) (hs : StateOK s.val) (hr : Result s.val r) : Out :=
  ⟨done s.val r,has_op (.group13 .out_ter_2) (.cons s.property (.cons (hr.typed hs) .nil))
    (emit hs hr)⟩

end JsProof.JSCert.Typed.Invariant.Control
