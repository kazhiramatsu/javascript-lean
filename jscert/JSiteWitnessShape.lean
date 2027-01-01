import JSiteTypedReads

/-!
A small, closed class of witness sorts whose typing evidence *alone*
implies cleanliness. This does not imply allocation or the truth of a
binding test. In particular builtin_get_own_prop has a partial producer
and is deliberately outside this class.

Every payload of a pair, list or option retains its own property. The
container need not be clean for projections to be usable. Nested options
of required sorts are also checked for the exact absent/present layout
needed by unsome_default.
-/
namespace JsProof.JSCert.Typed.Witness
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
set_option backward.match.sparseCases false
set_option Elab.async false

def required : Ty → Bool
  | .t_builtin_can_put | .t_builtin_default_value | .t_builtin_define_own_prop
  | .t_builtin_delete | .t_builtin_get | .t_builtin_get_prop | .t_builtin_has_instance
  | .t_builtin_has_prop | .t_builtin_put | .t_call | .t_construct
  | .t_binary_op | .t_unary_op | .t_unary | .t_bits | .t_math
  | .t_codetype | .t_conv | .t_specfn | .t_preftype | .t_native_error
  | .t_env_loc | .t_object_loc | .t_prealloc => true
  | .opt a => required a
  | _ => false

def covered : Ty → Bool
  | .pair a b => covered a || covered b
  | .seq a | .opt a => covered a
  | .t_execution_ctx => true
  | t => required t

def Preserved : Ty → T → Prop
  | .pair a b, x => ∀ y z, x = pair y z → Preserved a y ∧ Preserved b z
  | .seq a, x =>
      (covered a = true → x.ok = true → ∃ ys, x = ls ys) ∧
      ∀ y ∈ x.args, Preserved a y
  | .t_execution_ctx, x => x.ok = true → ∃ l v t b, x = ctx (ls l) (ls v) t b
  | .opt a, x =>
      (required a = true → x = absent ∨ ∃ y, x = present y) ∧
      ∀ y ∈ x.args, Preserved a y
  | t, x => required t = true → x.ok = true

inductive Supplied : List Ty → List T → Prop where
  | nil : Supplied [] []
  | cons : Has a x → Preserved a x → Supplied ts xs → Supplied (a :: ts) (x :: xs)

def Carries (k : String) (ts : List Ty) (a : Ty) : Prop :=
  ∀ {xs}, Supplied ts xs → Preserved a (op {} k xs)

variable {a b : Ty} {k : String} {ts : List Ty} {xs : List T} {x y : T}

theorem active (req : required a = true) : covered a = true := by
  induction a <;> first | exact req | contradiction | skip
  case opt _ ih => exact ih req

theorem ignored (off : covered a = false) : Preserved a x := by
  induction a generalizing x <;> first
    | exact fun on => False.elim (Bool.false_ne_true (off.symm.trans on))
    | skip
  case opt t ih =>
    have ht : covered t = false := off
    exact ⟨fun req => False.elim (Bool.false_ne_true (ht.symm.trans (active req))),fun _ _ => ih ht⟩
  case t_execution_ctx => contradiction
  case seq t ih =>
    have ht : covered t = false := off
    exact ⟨fun on => False.elim (Bool.false_ne_true (ht.symm.trans on)),fun _ _ => ih ht⟩
  case pair u v ih jh =>
    have split : covered u = false ∧ covered v = false := by simpa [covered] using off
    exact fun _ _ _ => ⟨ih split.1, jh split.2⟩

theorem skipResult (off : covered a = false) : Carries k ts a :=
  fun _ => ignored off

theorem rejected (off : required a = false) : Preserved a (.fault k) := by
  cases a <;> first
    | exact fun on => False.elim (Bool.false_ne_true (off.symm.trans on))
    | contradiction
    | skip
  case opt t =>
    have ht : required t = false := off
    exact ⟨fun yes => False.elim (Bool.false_ne_true (ht.symm.trans yes)),fun _ mem => nomatch mem⟩
  case t_execution_ctx => simp [Preserved,T.ok]
  case seq => exact ⟨fun _ bad => by simp [T.ok] at bad, fun _ mem => nomatch mem⟩
  case pair => exact fun _ _ h => nomatch h

theorem clean (req : required a = true) (h : Preserved a x) : x.ok = true := by
  induction a generalizing x <;> first | exact h req | contradiction | skip
  case opt t ih =>
    rcases h.1 req with rfl | ⟨v,rfl⟩
    · simp [absent,atom,T.ok]
    · have hv := ih req (h.2 v (List.mem_singleton_self _))
      simp [present,T.ok,hv]

theorem pureResult (h : Preserved a (op {} k [])) : Carries k [] a := by
  intro _ args
  cases args
  exact h

theorem nodeCase (r : route k xs.length = some (k,xs.length,"node"))
    (complete : required a = true → xs.all T.ok = true)
    (step : Preserved a (.node k xs)) : Preserved a (op {} k xs) := by
  cases ok : xs.all T.ok with
  | true => rw [(Site.node_iff r k xs).mpr ⟨rfl,rfl,ok⟩]; exact step
  | false =>
    have off : required a = false := by
      cases yes : required a
      · rfl
      · exact False.elim (Bool.false_ne_true (ok.symm.trans (complete yes)))
    simpa [op,ok] using (rejected (k:=k) off)

theorem computeCase (r : route k xs.length = some (k,xs.length,"compute"))
    (complete : required a = true → xs.all T.ok = true)
    (step : xs.all T.ok = true → Preserved a ((compute {} k xs).getD (.fault k))) :
    Preserved a (op {} k xs) := by
  unfold route at r
  cases ok : xs.all T.ok with
  | true => simpa [op,ok,r] using step ok
  | false =>
    have off : required a = false := by
      cases yes : required a
      · rfl
      · exact False.elim (Bool.false_ne_true (ok.symm.trans (complete yes)))
    simpa [op,ok] using (rejected (k:=k) off)

end JsProof.JSCert.Typed.Witness
