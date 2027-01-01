import JPreservationSequenceAbort
import JSiteTyped

/-!
Reusable introduction and inversion on the statement families. An
Exact proof constructs a finite execution and excludes *all* other
outputs, including a possible derivation by automatic propagation.
The search rules additionally need a typed list spine. Without this,
the tail argument of the overloaded cons operation would be ambiguous.
-/
namespace JsProof.JSCert.Typed.Invariant.Switch
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {p : Ext} {o u : Out}

abbrev Rows := E (.seq .t_switchclause)
abbrev Body := E (.seq .t_stat)
abbrev Key := E .t_expr
abbrev Val := E .t_value
abbrev Reply := E (.reply .t_value)
abbrev Saved := E .t_resvalue
abbrev Labels := E (.seq .t_label)

structure Exact (cfg : Input) (st : St) (cx : Ctx) (p : Ext) (o : Out) : Prop where
  run : Execution.Derives cfg (.stat st cx p o)
  unique : ∀ {u}, Execution.Derives cfg (.stat st cx p u) → u = o

variable {k : String} {xs : List T} {i : Tag}

theorem Exact.iff (r : Exact cfg st cx p o) :
    Execution.Derives cfg (.stat st cx p u) ↔ u = o :=
  ⟨r.unique,fun e => e.symm ▸ r.run⟩

theorem rule (shape : p.val = .node k xs) (nz : k ≠ "") (head : tag k = i)
    (d : Execution.Derives cfg (.stat st cx p o))
    (bypass : ∀ {z : Ext} {u : Out}, z.val = .node k xs → Bypass z u → u = o)
    (force : ∀ {z : Ext} {u : Out}, z.val = .node k xs → Clause cfg i st cx z u → u = o) :
    Exact cfg st cx p o := by
  refine ⟨d,?_⟩
  intro u actual
  rcases reveal actual shape nz with b | step
  · exact bypass shape b
  · rw [head] at step
    exact force shape step

theorem direct (shape : p.val = .node k xs) (nz : k ≠ "") (head : tag k = i)
    (none : outAt (.node k xs) = absent)
    (d : Execution.Derives cfg (.stat st cx p o))
    (force : ∀ {z : Ext} {u : Out}, z.val = .node k xs → Clause cfg i st cx z u → u = o) :
    Exact cfg st cx p o :=
  rule shape nz head d (fun eq b => False.elim (b.invalid (eq.symm ▸ none))) force

theorem received (shape : p.val = .node k xs) (nz : k ≠ "") (head : tag k = i)
    {v : T} (seen : outAt (.node k xs) = present (normalOut st.val v))
    (state : StateOK st.val) (value : Normal st.val v)
    (d : Execution.Derives cfg (.stat st cx p o))
    (force : ∀ {z : Ext} {u : Out}, z.val = .node k xs → Clause cfg i st cx z u → u = o) :
    Exact cfg st cx p o :=
  rule shape nz head d (fun eq b => False.elim
    (Sequence.cannot_skip b (eq.symm ▸ seen) state value)) force

theorem nil_rows : (@F.nil_0 .t_switchclause).val = ls [] :=
  compute_eq (k := "nil") (xs := []) (v := ls []) r321 rfl rfl

def cons (e : Key) (t : Body) (q : Rows) : Rows :=
  F.sym47 (F.switchclause_intro_2 e t) q

def item (e : Key) (t : Body) : T := .node "switchclause_intro" [e.val,t.val]

variable {e f : Key} {a b : Body} {q r : Rows}

theorem cons_data (ok : (cons e a q).val.ok = true) :
    (cons e a q).val = ls (item e a :: q.val.args) ∧ q.val = ls q.val.args := by
  change (op {} "::" [op {} "switchclause_intro" [e.val,a.val],q.val]).ok = true at ok
  have args := inputs ok
  have elem := node_eq r992 (inputs (Shape.both args).1)
  obtain ⟨tail,ht⟩ := (Stored.typed q.property).1 rfl (Shape.both args).2
  refine ⟨compute_eq r47 args ?_,?_⟩
  · change compute {} "::" [op {} "switchclause_intro" [e.val,a.val],q.val] = _
    rw [elem,ht]
    rfl
  · rw [ht]
    rfl

theorem cons_ne_nil (eq : cons e a q = F.nil_0) : False := by
  have nil : (cons e a q).val = ls [] := (congrArg Subtype.val eq).trans nil_rows
  have bad := (cons_data (e := e) (a := a) (q := q) (by rw [nil]; exact (Source.nil (a := .t_switchclause)).clean)).1
  rw [nil] at bad
  cases bad

theorem cons_inj (ok : (cons e a q).val.ok = true)
    (eq : cons e a q = cons f b r) : e = f ∧ a = b ∧ q = r := by
  obtain ⟨left,L⟩ := cons_data ok
  obtain ⟨right,R⟩ := cons_data (e := f) (a := b) (q := r) (eq ▸ ok)
  have same := congrArg Subtype.val eq
  rw [left,right] at same
  obtain ⟨first,tail⟩ := List.cons.inj (T.node.inj same).2
  obtain ⟨x,y⟩ := pair_args (T.node.inj first).2
  exact ⟨Subtype.ext x,Subtype.ext y,Subtype.ext
    (L.trans ((congrArg ls tail).trans R.symm))⟩

end JsProof.JSCert.Typed.Invariant.Switch
