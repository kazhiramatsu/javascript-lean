import JSiteTyped

/-!
Precise limits of a universal safety claim over arbitrary candidates.

An accessor with Boolean getter and setter is ill-defined even though
both operands are individually safe ES5 values (invalidAccessor). The
constructors below propagate that same failure through typed terms. They
do not rely on exotic host values, a malformed initial heap or a parser.

These are candidate failures. A rejected candidate need not satisfy the
current test. No claim about an accepted rule or reachability follows.
-/
namespace JsProof.JSCert.Typed.Rejected
open Concrete Total

set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
set_option Elab.async false

def Bad (a : Ty) := ∃ x : E a, x.val.ok = false

theorem head {x : T} {xs : List T} (bad : x.ok = false) : (x :: xs).all T.ok = false := by
  simp [bad]

theorem later {x : T} {xs : List T} (bad : xs.all T.ok = false) : (x :: xs).all T.ok = false := by
  simp [bad]

theorem failed (k : String) (xs : List T) (bad : xs.all T.ok = false) :
    op {} k xs = .fault k := by simp [op,bad]

theorem propagate (k : String) (xs : List T) (bad : xs.all T.ok = false) :
    (op {} k xs).ok = false := by rw [failed k xs bad]; simp [T.ok]

theorem either {a : Ty} (p : Prop) (x y : E a)
    (left : x.val.ok = false) (right : y.val.ok = false) :
    (choose p x y).val.ok = false := by
  unfold choose
  split <;> assumption

theorem rejected {a : Ty} (x : E a) (k : String) (eq : x.val = .fault k) :
    x.val = .fault k ∧ ¬ Safe x := by
  refine ⟨eq,fun good => ?_⟩
  have clean := good.2
  rw [eq] at clean
  simp [T.ok] at clean

theorem accessor : Bad .t_attributes_accessor := by
  obtain ⟨a,_,fault,_⟩ := Stored.trackedFault
  exact ⟨a,by rw [fault]; simp [T.ok]⟩

theorem attrs : Bad .t_attributes := by
  obtain ⟨a,bad⟩ := accessor
  exact ⟨F.attributes_accessor_of_1 a,propagate "attributes_accessor_of" [a.val] (head bad)⟩

theorem value : Bad .t_value := by
  obtain ⟨a,bad⟩ := accessor
  exact ⟨F.attributes_accessor_get_1 a,propagate "attributes_accessor_get" [a.val] (head bad)⟩

theorem data : Bad .t_attributes_data := by
  obtain ⟨v,bad⟩ := value
  exact ⟨F.attributes_data_intro_constant_1 v,propagate "attributes_data_intro_constant" [v.val] (head bad)⟩

theorem flag : Bad .t_bool := by
  obtain ⟨a,bad⟩ := attrs
  exact ⟨F.attributes_is_data_1 a,propagate "attributes_is_data" [a.val] (head bad)⟩

theorem primitive : Bad .t_prim := by
  obtain ⟨b,bad⟩ := flag
  exact ⟨F.prim_bool_1 b,propagate "prim_bool" [b.val] (head bad)⟩

theorem number : Bad .t_number := by
  obtain ⟨p,bad⟩ := primitive
  exact ⟨F.convert_prim_to_number_1 p,propagate "convert_prim_to_number" [p.val] (head bad)⟩

theorem text : Bad .t_string := by
  obtain ⟨b,bad⟩ := flag
  exact ⟨F.convert_bool_to_string_1 b,propagate "convert_bool_to_string" [b.val] (head bad)⟩

theorem label : Bad .t_label := by
  obtain ⟨s,bad⟩ := text
  exact ⟨F.label_string_1 s,propagate "label_string" [s.val] (head bad)⟩

theorem expr : Bad .t_expr := by
  obtain ⟨s,bad⟩ := text
  exact ⟨F.expr_identifier_1 s,propagate "expr_identifier" [s.val] (head bad)⟩

theorem functionBody : Bad .t_funcbody := by
  obtain ⟨s,bad⟩ := text
  let p := F.prog_intro_2 F.false_0 F.nil_0
  exact ⟨F.funcbody_intro_2 p s,propagate "funcbody_intro" [p.val,s.val] (later (head bad))⟩

theorem resultValue : Bad .t_resvalue := by
  obtain ⟨v,bad⟩ := value
  exact ⟨F.resvalue_value_1 v,propagate "resvalue_value" [v.val] (head bad)⟩

theorem mutability : Bad .t_mutability := by
  obtain ⟨b,bad⟩ := flag
  exact ⟨F.mutability_of_bool_1 b,propagate "mutability_of_bool" [b.val] (head bad)⟩

theorem obj : Bad .t_object := by
  obtain ⟨v,bad⟩ := value
  exact ⟨F.object_new_2 v F.lit2,propagate "object_new" [v.val,F.lit2.val] (head bad)⟩

theorem read : Bad .t_builtin_get_own_prop := by
  obtain ⟨o,bad⟩ := obj
  exact ⟨F.object_get_own_prop__1 o,propagate "object_get_own_prop_" [o.val] (head bad)⟩

theorem state : Bad .t_state := by
  obtain ⟨o,bad⟩ := obj
  let l : E .t_object_loc := ⟨loc 0,.objectId 0⟩
  exact ⟨F.object_write_3 F.state_initial_0 l o,propagate "object_write"
    [F.state_initial_0.val,l.val,o.val] (later (later (head bad)))⟩

theorem outcome : Bad .t_out := by
  obtain ⟨s,bad⟩ := state
  exact ⟨F.out_void_1 s,propagate "out_void" [s.val] (head bad)⟩

theorem environment : Bad .t_env_record := by
  obtain ⟨b,bad⟩ := flag
  let l : E .t_object_loc := ⟨loc 0,.objectId 0⟩
  exact ⟨F.env_record_object_2 l b,propagate "env_record_object" [l.val,b.val] (later (head bad))⟩

theorem declarative : Bad .t_decl_env_record := by
  obtain ⟨s,bad⟩ := text
  let d : E .t_decl_env_record := ⟨nilV,.emptyEnv⟩
  exact ⟨F.decl_env_record_rem_2 d s,propagate "decl_env_record_rem" [d.val,s.val] (later (head bad))⟩

theorem scopeChain : Bad (.seq .t_env_loc) := by
  obtain ⟨b,bad⟩ := flag
  let c := F.execution_ctx_initial_1 b
  have failedCtx : c.val.ok = false := propagate "execution_ctx_initial" [b.val] (head bad)
  exact ⟨F.execution_ctx_lexical_env_1 c,propagate "execution_ctx_lexical_env" [c.val] (head failedCtx)⟩

theorem optional {a : Ty} (w : Bad a) : Bad (.opt a) := by
  obtain ⟨x,bad⟩ := w
  exact ⟨F.Some_1 x,propagate "Some" [x.val] (head bad)⟩

theorem singleton {a : Ty} (w : Bad a) : Bad (.seq a) := by
  obtain ⟨x,bad⟩ := w
  exact ⟨F.sym47 x F.nil_0,propagate "::" [x.val,(@F.nil_0 a).val] (head bad)⟩

end JsProof.JSCert.Typed.Rejected
