import JPreservationWithConstruct

/-!
Only a normal return carrying a location can feed the object literal
initializer. The explicit constructor output rules out propagation,
and the nil member list excludes writes or getter definitions.
-/
namespace JsProof.JSCert.Typed.Invariant.WithStmt
open Concrete Total Total.Heap Window Control
open Script.Global (Ptr Expression quiet quiet_normal)
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st next : St} {cx : Ctx} {o : Out} {e : Expression}
variable {s t c x y z : T} {n : Nat}

theorem literal_eq : literal.val = .node "expr_object" [nilV] := by
  change op {} "expr_object" [(@F.nil_0 (.pair .t_propname .t_propbody)).val] = _
  rw [nil_eq]
  exact node_eq r261 (by simp [nilV,atom,T.ok])

theorem literal_source : Source .t_expr literal.val := by
  rw [literal_eq]
  exact .node rfl (.group12 .expr_object_1) r261 (.args .nil .noArgs)

theorem same_address (eq : asVal x = address n) : x = address n := by
  cases x <;> first | exact eq | cases eq

theorem read_as {k : String} (routeOk : route k 1 = some (k,1,"compute"))
    (act : compute {} k [x] = some (asVal x))
    (eq : op {} k [x] = address n) : x = address n := by
  have clean : x.ok = true := single_arg (by rw [eq]; exact pointer_clean _)
  rw [compute_eq routeOk (single_ok clean) act] at eq
  exact same_address eq

theorem read_out (eq : op {} "out_ter" [t,op {} "res_normal"
    [op {} "resvalue_value" [x]]] = normalOut s (address n)) :
    t = s ∧ x = address n := by
  obtain ⟨r,h⟩ := read_normal eq
  exact ⟨r,read_as r485 rfl (same_address h)⟩

theorem Prepared.nil_only (h : Prepared st.val n)
    (run : Execution.Derives cfg (.expr h.store cx e o))
    (code : e.val = .node "expr_object_1" [address n,nilV]) : o = h.out := by
  cases at_expr_object_1 run code (quiet rfl) with
  | red_expr_object_1_nil _ _ l =>
    have same : l = pointer n := Subtype.ext (pair_args (unwrap r263 code).2).1
    rw [same]
    rfl
  | red_expr_object_1_cons =>
    exact False.elim (no_cons _ _ (pair_args (unwrap r263 code).2).2)

theorem Prepared.initialized (h : Prepared st.val n)
    (run : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "expr_object_0" [normalOut h.store.val (address n),nilV]) :
    o = h.out := by
  cases at_expr_object_0 run code
    (quiet_normal rfl h.final (.value h.value)) with
  | red_expr_object_0 _ post _ l args _ child =>
    obtain ⟨observed,empty⟩ := pair_args (unwrap r262 code).2
    obtain ⟨sEq,addr⟩ := read_out observed
    have state : post = h.store := Subtype.ext sEq
    rw [state] at child
    apply h.nil_only child
    change op {} "expr_object_1" [l.val,args.val] = _
    rw [empty,read_as r1015 rfl addr]
    exact node_eq r263 (both_ok (pointer_clean _) (by simp [nilV,atom,T.ok]))

theorem Prepared.literal_only (h : Prepared st.val n)
    (run : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = literal.val) : o = h.out := by
  rw [literal_eq] at code
  cases at_expr_object run code (quiet rfl) with
  | red_expr_object _ _ args created _ first tail =>
    rw [h.constructed first constructor_eq] at tail
    apply h.initialized tail
    change op {} "expr_object_0" [h.out.val,args.val] = _
    rw [h.out_eq,singleton (unwrap r261 code).2]
    exact node_eq r262 (both_ok (normal_ok h.final h.value) (by simp [nilV,atom,T.ok]))

theorem Prepared.literal_iff (h : Prepared st.val n) :
    Execution.Derives cfg (.expr st cx literal o) ↔ o = h.out := by
  refine ⟨fun d => h.literal_only d rfl,?_⟩
  rintro rfl
  exact .red_expr_object st cx F.nil_0 h.out h.out h.create
    (.red_expr_object_0 st h.store cx (pointer n) F.nil_0 h.out
      (.red_expr_object_1_nil _ _ _))

end JsProof.JSCert.Typed.Invariant.WithStmt
