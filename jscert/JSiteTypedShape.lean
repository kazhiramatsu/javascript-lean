import JSiteTypedProgram

/-!
A fragment of shape information already follows from the *construction*
of Has. Internal faults are possible, so the leaf guarantees apply only
after an independent cleanliness proof. The compound clauses are needed
for polymorphic pairs, membership, and option elimination. In particular
no cleanliness of the parent collection is assumed by those projections.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total Objects SiteModel
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option backward.match.sparseCases false

def branchSort : Ty → Bool
  | .t_expr | .t_stat | .t_switchbody | .t_switchclause | .t_propbody
  | .t_label | .t_unary_op | .t_binary_op => true
  | _ => false

def treeSort : Ty → Bool
  | .opt a | .seq a => treeSort a
  | .pair a b => treeSort a && treeSort b
  | .t_string | .t_number | .t_literal | .t_propname | .t_funcbody => true
  | t => branchSort t

def tracked : Ty → Bool
  | .t_string | .t_prim | .t_value | .t_propname => true
  | .t_expr | .t_stat | .t_switchbody | .t_switchclause | .t_propbody
  | .t_label | .t_unary_op | .t_binary_op => true
  | .t_bool | .t_preftype | .predicate _ => true
  | .t_prog | .t_element | .t_funcbody | .t_funcdecl | .t_literal => true
  | .t_state | .t_object | .t_execution_ctx | .t_env_record => true
  -- The tag of each environment list matters even when no separate
  -- representation of its individual locations is needed.
  | .t_object_loc | .t_prealloc | .t_native_error | .t_env_loc => true
  | .t_int | .t_number | .t_unary | .t_math | .t_bits | .t_specfn | .t_conv => true
  | .t_ref | .t_res | .t_descriptor | .t_attributes | .t_attributes_data | .t_attributes_accessor => true
  | .opt a => tracked a
  | .seq a => tracked a
  | .pair a b => tracked a || tracked b
  | _ => false

def Stable : Ty → T → Prop
  | .seq a, x =>
      (tracked a = true → x.ok = true → ∃ ys, x = ls ys) ∧
      ∀ y ∈ x.args, Stable a y
  | .opt a, x =>
      (tracked a = true → x.ok = true → x = absent ∨ ∃ y, x = present y) ∧
      ∀ y ∈ x.args, Stable a y
  | .pair a b, x =>
      ((tracked a || tracked b) = true → x.ok = true → ∃ y z, x = pair y z) ∧
      ∀ y z, x = pair y z → Stable a y ∧ Stable b z
  | .t_value, x => x.ok = true → ∃ v, x = .val v
  | .t_prim, x => x.ok = true → ∃ d, x = .val (.primitive d)
  | .t_string, x => x.ok = true → Textual x
  | .t_propname, x => x.ok = true → Scanned x ∧ ∃ d, x.atN 0 = .val (.primitive d)
  | .t_expr, x | .t_stat, x | .t_switchbody, x | .t_switchclause, x | .t_propbody, x
  | .t_label, x | .t_unary_op, x | .t_binary_op, x => x.ok = true → Scanned x
  | .t_bool, x => x.ok = true → ∃ b, x = flag b
  | .t_preftype, x => x.ok = true → x = atom "preftype_string" ∨ x = atom "preftype_number"
  | .predicate _, x => x.ok = true → ∃ v, x = .node "eqSection" [v]
  | .t_prog, x => x.ok = true → Program x
  | .t_element, x => x.ok = true → Item x
  | .t_funcbody, x => x.ok = true → Body x
  | .t_funcdecl, x => x.ok = true → Declaration x
  | .t_literal, x => x.ok = true → x = atom "literal_null" ∨
      ∃ k d, x = .node k [.val (.primitive d)] ∧ Plain k = true
  | .t_state, x => Frame x
  | .t_object, x => x.ok = true → Record x
  | .t_execution_ctx, x => x.ok = true → ∃ l v t b, x = ctx (ls l) (ls v) (.val t) (flag b)
  | .t_env_record, x => EnvEntry x
  | .t_object_loc, x | .t_prealloc, x => x.ok = true → Address x
  | .t_native_error, x => x.ok = true → ∃ k, x = atom k ∧
      k ∈ ["native_error_eval","native_error_ref","native_error_range",
           "native_error_syntax","native_error_type","native_error_uri"]
  | .t_int, x => x.ok = true → ∃ i, x = .z i
  | .t_number, x => x.ok = true → ∃ n, x = num n
  | .t_unary, x => x.ok = true → ∃ k, x = atom k ∧ k ∈ ["add_one","sub_one"]
  | .t_math, x => x.ok = true → x.tag ∈ "JsNumber.add" :: maths ∧ x = atom x.tag
  | .t_bits, x => x.ok = true → x.tag ∈ bitFns ++ shifts ∧ x = atom x.tag
  | .t_conv, x | .t_specfn, x => x.ok = true → ∃ k, x = atom k ∧ k ∈ unaryFns
  | .t_ref, x => x.ok = true → ∃ a b c, x = .node "ref" [a,units b,flag c]
  | .t_res, x => x.ok = true → ∃ a b c, x = .node "res" [a,b,c]
  | .t_descriptor, x => x.ok = true → ∃ f, x = .fields f
  | .t_attributes, x => x.ok = true → ∃ d, x = .attr d
  | .t_attributes_data, x => x.ok = true → ∃ v w e c, x = .attr (.data v w e c)
  | .t_attributes_accessor, x => x.ok = true → ∃ g s e c, x = .attr (.accessor g s e c)
  | _, _ => True

inductive Many : List Ty → List T → Prop where
  | nil : Many [] []
  | cons : Stable a x → Many ts xs → Many (a :: ts) (x :: xs)

def Produces (k : String) (ts : List Ty) (s : Ty) : Prop :=
  ∀ {xs}, Many ts xs → Stable s (op {} k xs)

variable {a b : Ty} {k : String} {ts : List Ty} {xs : List T} {x y : T}

theorem irrelevant (h : tracked a = false) : Stable a x := by
  induction a generalizing x <;> first | exact True.intro | contradiction | skip
  case opt t ih =>
    have off : tracked t = false := h
    exact ⟨fun no => False.elim (Bool.false_ne_true (off.symm.trans no)), fun _ _ => ih off⟩
  case seq t ih =>
    have bad : tracked t = false := h
    exact ⟨fun no => False.elim (Bool.false_ne_true (bad.symm.trans no)), fun _ _ => ih bad⟩
  case pair u v left right =>
    have e : tracked u = false ∧ tracked v = false := by simpa [tracked] using h
    have off : (tracked u || tracked v) = false := h
    exact ⟨fun no => False.elim (Bool.false_ne_true (off.symm.trans no)),
      fun _ _ _ => ⟨left e.1, right e.2⟩⟩

theorem unrelated (h : tracked a = false) : Produces k ts a :=
  fun _ => irrelevant h

theorem fault (a : Ty) (k : String) : Stable a (.fault k) := by
  cases a <;> first
    | exact True.intro
    | exact Frame.rejected k
    | exact EnvEntry.rejected k
    | simp [Stable, T.ok, T.args, pair]

theorem computed (r : route k xs.length = some (k,xs.length,"compute"))
    (h : xs.all T.ok = true → Stable a ((compute {} k xs).getD (.fault k))) :
    Stable a (op {} k xs) := by
  unfold route at r
  cases c : xs.all T.ok with
  | false => simpa [op,c] using fault a k
  | true => simpa [op,c,r] using h c

theorem stored (r : route k xs.length = some (k,xs.length,"node"))
    (h : Stable a (.node k xs)) : Stable a (op {} k xs) := by
  cases c : xs.all T.ok with
  | false => simpa [op,c] using fault a k
  | true => rw [(Site.node_iff r k xs).mpr ⟨rfl,rfl,c⟩]; exact h

theorem noneRule : Produces "None" [] (.opt a) := by
  intro _ h
  cases h
  apply stored (xs:=[]) r69
  exact ⟨fun _ _ => .inl rfl, fun _ el => nomatch el⟩

theorem someRule : Produces "Some" [a] (.opt a) := by
  intro _ h
  cases h with
  | cons hx rest =>
    cases rest
    apply stored (xs:=[_]) r70
    refine ⟨fun _ _ => .inr ⟨_,rfl⟩,?_⟩
    intro v el
    cases List.mem_singleton.mp el
    exact hx

theorem pairRule : Produces "," [a,b] (.pair a b) := by
  intro _ h
  cases h with
  | cons hx tail =>
    cases tail with
    | cons hy rest =>
      cases rest
      apply stored (xs:=[_,_]) r42
      refine ⟨fun _ _ => ⟨_,_,rfl⟩,?_⟩
      intro u v eq
      cases eq
      exact ⟨hx,hy⟩

theorem unboxRule : Produces "unsome_default" [a,.opt a] a := by
  intro _ h
  cases h with
  | @cons _ d _ _ hd tail =>
    cases tail with
    | @cons _ o _ _ ho rest =>
      cases rest
      apply computed (xs:=[d,o]) r1013
      intro _
      change Stable a (o.orElseV d)
      unfold T.orElseV
      split
      · exact hd
      · unfold T.atN
        cases val : o.args[0]? with
        | none => exact fault _ _
        | some v => exact ho.2 v (List.mem_of_getElem? val)

theorem listRule (h : ∀ y ∈ xs, Stable a y) : Stable (.seq a) (ls xs) :=
  ⟨fun _ _ => ⟨xs,rfl⟩,h⟩

theorem nilRule : Produces "nil" [] (.seq a) := by
  intro _ h
  cases h
  apply computed (xs:=[]) r321
  exact fun _ => listRule (xs:=[]) (fun _ p => nomatch p)

theorem consRule : Produces "::" [a,.seq a] (.seq a) := by
  intro _ h
  cases h with
  | @cons _ x _ _ hx tail =>
    cases tail with
    | @cons _ t _ _ ht rest =>
      cases rest
      apply computed (xs:=[x,t]) r47
      intro _
      apply listRule (xs:=x :: t.args)
      intro y p
      rcases List.mem_cons.mp p with rfl | p
      · exact hx
      · exact ht.2 y p

theorem snocRule : Produces "&" [.seq a,a] (.seq a) := by
  intro _ h
  cases h with
  | @cons _ t _ _ ht tail =>
    cases tail with
    | @cons _ x _ _ hx rest =>
      cases rest
      apply computed (xs:=[t,x]) r38
      intro _
      apply listRule (xs:=t.args ++ [x])
      intro y p
      rcases List.mem_append.mp p with p | p
      · exact ht.2 y p
      · cases List.mem_singleton.mp p
        exact hx

theorem appendRule (r : route k 2 = some (k,2,"compute"))
    (eval : ∀ u v, compute {} k [ls u, ls v] = some (ls (u ++ v))) :
    Produces k [.seq a,.seq a] (.seq a) := by
  cases tr : tracked a with
  | false => exact unrelated (by simpa [tracked] using tr)
  | true =>
    intro _ h
    cases h with
    | @cons _ x _ _ hx tail =>
      cases tail with
      | @cons _ y _ _ hy rest =>
        cases rest
        apply computed (xs:=[x,y]) r
        intro ok
        obtain ⟨u,rfl⟩ := hx.1 tr (Site.first ok)
        obtain ⟨v,rfl⟩ := hy.1 tr (Site.first (Site.rest ok))
        rw [eval]
        apply listRule (xs:=u ++ v)
        intro z p
        rcases List.mem_append.mp p with p | p
        · exact hx.2 z p
        · exact hy.2 z p

end JsProof.JSCert.Typed.Stored
