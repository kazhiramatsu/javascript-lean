import JSiteSymbol

/-!
The symbol witness is not an admissible ES5 input. The first subgoal
for a lazy conditional is forced to fail even before we constrain the
result of the parent rule.
-/
namespace JsProof.JSCert.Typed.Inspection
open Concrete Total Invariant Routing
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option backward.match.sparseCases false
set_option Elab.async false

def Lazy (x : T) : Prop := ∃ a t b,
  x = .node "expr_lazy_op_1" [a,.node "specret_val" [t,.val (.symbol 0)],b]
def Convert (x : T) : Prop := x = .node "spec_to_boolean" [.val (.symbol 0)]

theorem excluded {s t : T} :
    ¬ Invariant.Code s (.reply .t_value) (.node "specret_val" [t,.val (.symbol 0)]) := by
  intro h
  cases h with
  | source src => cases src with
    | node syn => cases syn
  | answer answer => cases answer
  | reply reply _ =>
    generalize eq : T.node "specret_val" [t,.val (.symbol 0)] = out at reply
    cases reply with
    | returned _ answer =>
      cases eq
      cases answer with
      | value v => exact outside t (by rw [rawExotic]; exact v)
    | abrupt => exact (by decide : "specret_val" ≠ "specret_out") (T.node.inj eq).1
  | node sig rt => exact (SiteModel.checked sig rt).layout

theorem sourceExcluded {s : T} {a b : T} :
    ¬ Source .t_expr (.node "expr_lazy_op_1" [a,.node "specret_val" [s,.val (.symbol 0)],b]) := by
  intro h
  cases h with
  | @node _ _ ts _ _ sig rt args =>
    have width : ts.length = 3 := by
      cases args with
      | args _ tail =>
        cases tail with
        | args _ tail =>
          cases tail with
          | args _ tail => cases tail; rfl
    obtain rfl := SiteModel.signature_unique sig (.group12 .expr_lazy_op_1_3) .expr .same rt width
    cases args with
    | args _ tail =>
      cases tail with
      | args answer _ => cases answer with | node syn => cases syn

theorem notInput {s : State} {c : Typed.Context} {o : Typed.Outcome} :
    ¬ InputOK (.expr s c (request s) o) := by
  intro h
  have code := (show Invariant.At s.val c.val _ _ from h).code
  rw [actual s (show Invariant.At s.val c.val _ _ from h).state.clean] at code
  cases code with
  | source src => cases src with | node syn => cases syn
  | expr src => exact sourceExcluded src
  | answer answer => cases answer
  | @node _ _ ts _ sig rt args =>
    have width : ts.length = 3 := by
      cases args with
      | args _ tail =>
        cases tail with
        | args _ tail =>
          cases tail with
          | args _ tail => cases tail; rfl
    obtain rfl := SiteModel.signature_unique sig (.group12 .expr_lazy_op_1_3) .same .same rt width
    cases args with
    | args _ tail =>
      cases tail with
      | args answer _ => exact excluded answer

theorem noLazy {k : String} {xs : List T}
    (rt : route k xs.length = some (k,xs.length,"node"))
    (other : k ≠ "expr_lazy_op_1") (hit : Lazy (op {} k xs)) : False := by
  obtain ⟨_,_,_,eq⟩ := hit
  exact other ((Site.node_iff rt _ _).mp eq).1

theorem noConvert {k : String} {xs : List T}
    (rt : route k xs.length = some (k,xs.length,"node"))
    (other : k ≠ "spec_to_boolean") (hit : Convert (op {} k xs)) : False :=
  other ((Site.node_iff rt _ _).mp hit).1

theorem forced {s : State} {v : E .t_value} {a : E .t_bool} {b : Expr}
    (hit : Lazy (F.expr_lazy_op_1_3 a (F.ret_2 s v) b).val) :
    Convert (F.spec_to_boolean_1 v).val := by
  obtain ⟨_,t,_,eq⟩ := hit
  obtain ⟨_,parts,ok⟩ := (Site.node_iff (k:="expr_lazy_op_1")
    (xs:=[a.val,(F.ret_2 s v).val,b.val]) r253 _ _).mp eq
  have item := (List.cons.inj (List.cons.inj parts).2).1
  have args := Site.inputs "ret" [s.val,v.val] (Site.first (Site.rest ok))
  have rr : (F.ret_2 s v).val = .node "specret_val" [s.val,v.val] := compute_eq (k:="ret") r486 args rfl
  rw [rr] at item
  have value := (List.cons.inj (List.cons.inj (T.node.inj item).2).2).1
  change op {} "spec_to_boolean" [v.val] = _
  rw [value]
  exact node_eq r864 (by simp [T.ok])

theorem noDefined {s : State} {c : Typed.Context} {v : E .t_value} {b : E .t_bool}
    (hit : Convert (F.spec_to_boolean_1 v).val)
    (bind : b = F.convert_value_to_boolean_1 v)
    (ok : defined (.expr s c (F.spec_to_boolean_1 v) (F.out_ter_2 s b)) = true) : False := by
  obtain ⟨_,args,_⟩ := (Site.node_iff (k:="spec_to_boolean") (xs:=[v.val]) r864 _ _).mp hit
  have value : v = exotic := Subtype.ext ((List.cons.inj args).1.trans rawExotic.symm)
  subst b
  subst v
  exact Bool.false_ne_true ((visibleFailure s c).symm.trans ok)

theorem convertCase {x : T} (h : Convert x) :
    x.tag ≠ "" ∧ ¬ Bypass x ∧ candidates x.tag = [11] := by
  unfold Convert at h
  subst x
  refine ⟨by decide,?_,by decide +kernel⟩
  rintro ⟨o,eq,_⟩
  change absent = present o.val at eq
  exact (by decide : "None" ≠ "Some") (T.node.inj eq).1

theorem lazyCase {x : T} (h : Lazy x) :
    x.tag ≠ "" ∧ ¬ Bypass x ∧ candidates x.tag = [10] := by
  obtain ⟨a,t,b,rfl⟩ := h
  refine ⟨(by decide : "expr_lazy_op_1" ≠ ""),?_,?_⟩
  · rintro ⟨o,eq,_⟩
    change absent = present o.val at eq
    exact (by decide : "None" ≠ "Some") (T.node.inj eq).1
  · change candidates "expr_lazy_op_1" = _
    decide +kernel

end JsProof.JSCert.Typed.Inspection
