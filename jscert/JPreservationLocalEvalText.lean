import JPreservationLocalEvalProgram

/-!
A parser entry is an explicit premise about the concrete configuration.
The table is external. No arbitrary string is certified by supplying
an unrelated program without a successful lookup at the selected mode.
The rules read the first argument, ignoring later *evaluated* arguments.
-/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

variable {post next : St} {xs : List T} {bit : Bool}
  {env : E .t_env_loc}
open Script.Global (nil_eq six variables_empty false_bit bit_out)

open Script.Global (arguments spelling atom_clean text_clean functions_empty seven eight)
variable {p : T} {program : E .t_prog} {tail : E (.seq .t_env_loc)}

variable {frame : St} {inner : Ctx} {lex : Path} {text : E .t_string}
variable {c : T}
variable {caller hit : Bool} {src : E .t_string} {task : Expression}

variable {direct : E .t_bool}

variable {r q : T} {record : E .t_res} {word : E .t_value}

variable {items : List T}

variable {actuals : E (.seq .t_value)} {name : E .t_string} {xs' : List T}

def argument (src : E .t_string) := F.value_prim_1 (F.prim_string_1 src)

theorem argument_eq (ok : src.val.ok = true) : (argument src).val = src.val := by
  obtain ⟨u,eq⟩ : ∃ u, src.val = units u := Stored.typed src.property ok
  change op {} "value_prim" [op {} "prim_string" [src.val]] = _
  rw [eq,compute_eq (v := units u) r440 (single_ok (text_clean u)) rfl]
  exact compute_eq r1016 (single_ok (text_clean u)) rfl

theorem argument_source (ok : src.val.ok = true)
    (eq : (argument name).val = src.val) : name = src := by
  have clean : (op {} "value_prim" [op {} "prim_string" [name.val]]).ok = true :=
    (congrArg T.ok eq).trans ok
  have valid : name.val.ok = true := single_arg (single_arg clean)
  exact Subtype.ext ((argument_eq valid).symm.trans eq)

theorem argument_type (ok : src.val.ok = true) (eq : word.val = src.val) :
    F.type_of_1 word = F.type_string_0 := by
  obtain ⟨u,shape⟩ : ∃ u, src.val = units u := Stored.typed src.property ok
  apply Subtype.ext
  change op {} "type_of" [word.val] = _
  rw [eq,shape]
  exact (compute_eq (v := atom "type_string") r1001 (single_ok (text_clean _)) rfl).trans
    (node_eq (k := "type_string") (xs := []) r1002 rfl).symm

theorem reads_first (clean : (ls (x :: xs')).ok = true) :
    op {} "arguments_from" [ls (x :: xs'),op {} "::" [v,nilV]] = yes ↔ v = x := by
  have test (valid : v.ok = true) :
      op {} "arguments_from" [ls (x :: xs'),op {} "::" [v,nilV]] = flag (v == x) := by
    rw [compute_eq (v := ls [v]) r47 (both_ok valid Catch.nil_ok) rfl]
    exact compute_eq r85 (both_ok clean (by simp [ls,T.ok,valid])) (by
      change some (flag ((v == x) && true)) = _
      rw [Bool.and_true])
  constructor
  · intro seen
    have valid : (op {} "arguments_from" [ls (x :: xs'),op {} "::" [v,nilV]]).ok = true :=
      by rw [seen]; exact yes_clean
    have slot := (Shape.both (inputs valid)).2
    rw [test (Shape.both (inputs slot)).1] at seen
    apply (T.beq_iff _ _).mp
    cases found : v == x
    · rw [found] at seen
      cases seen
    · rfl
  · rintro rfl
    have valid : v.ok = true := by
      simp only [ls,T.ok,List.all_cons,Bool.and_eq_true_iff] at clean
      exact clean.1
    rw [test valid,(T.beq_iff _ _).mpr rfl]
    rfl

theorem first_arg (clean : actuals.val.ok = true) (start : actuals.val = ls (x :: xs')) :
    holds (F.arguments_from_2 actuals (F.sym47 word F.nil_0)) ↔ word.val = x := by
  change op {} _ [actuals.val,op {} _ [word.val,(@F.nil_0 .t_value).val]] = _ ↔ _
  rw [start,nil_eq]
  exact reads_first (start ▸ clean)

end JsProof.JSCert.Typed.Invariant.Local
