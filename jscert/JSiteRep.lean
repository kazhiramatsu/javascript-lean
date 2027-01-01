import JTotal

/-!
Structural requirements on raw representatives, independent of heap liveness.
The tags of record projections are checked before their widths are used.
Paths only descend through actually stored operands. For example, the
second field of an out_ter is normal r; it does not expose its argument r.
-/
namespace JsProof.JSCert.Typed.SiteModel
open Concrete Objects Values
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- Lower bounds are specified separately from the tag so that field
access cannot be justified just by finding a sufficiently long node. -/
def Tagged (tag : String) (n : Nat) (x : T) : Prop :=
  x.tag = tag ∧ x.args.length = n

def Form : Ty → T → Prop
  | .t_int, x => ∃ i, x = .z i
  | .t_bool, x => ∃ b, x = flag b
  | .t_number, x => ∃ n, x = num n
  | .t_string, x => ∃ u, x = units u
  | .t_object_loc, x | .t_prealloc, x => ∃ i, x = loc i
  | .t_value, x => ∃ v, x = .val v
  | .t_prim, x => ∃ v, x = .val (.primitive v)
  | .t_attributes, x => ∃ d, x = .attr d
  | .t_attributes_data, x => ∃ v w e c, x = .attr (.data v w e c)
  | .t_attributes_accessor, x => ∃ g s e c, x = .attr (.accessor g s e c)
  | .t_descriptor, x => ∃ f, x = .fields f
  | .t_state, x => ∃ objs env i, x = .node "state" [objs, env, .z i]
  | .t_object, x => ∃ o c slots, x = .node "object" [.obj o, c, slots]
  | .t_execution_ctx, x => Tagged "ctx" 4 x
  | .t_ref, x => Tagged "ref" 3 x
  | .t_res, x => Tagged "res" 3 x
  | .t_prog, x => Tagged "prog_intro" 2 x
  | .t_funcbody, x => Tagged "funcbody_intro" 2 x
  | .t_funcdecl, x => Tagged "funcdecl_intro" 3 x
  | .t_literal, x => x = atom "literal_null" ∨ x.args.length = 1
  | .seq _, x => ∃ xs, x = ls xs
  | .opt _, x => x = absent ∨ ∃ v, x = present v
  | .pair _ _, x => Tagged "," 2 x
  | .t_out, x => x = atom "out_div" ∨ Tagged "out_ter" 2 x
  | .reply _, x => Tagged "specret_out" 1 x ∨ Tagged "specret_val" 2 x
  | _, _ => True

/-- Only the noncomputing, representational coercions to extended syntax.
In particular no inverse of a computed helper is a constructor. -/
inductive View : Ty → Ty → Prop where
  | same : View s s
  | prog : View .t_prog .t_ext_prog
  | stat : View .t_stat .t_ext_stat
  | expr : View .t_expr .t_ext_expr

inductive Edge : Ty → T → Ty → T → Prop where
  | operand {k ts s u t x} {xs : List T} {i : Nat} (sig : Signature k ts s) (view : View s u)
      (kind : Total.route k xs.length = some (k, xs.length, "node"))
      (width : ts.length = xs.length)
      (typeAt : ts[i]? = some t) (valueAt : xs[i]? = some x) :
      Edge u (.node k xs) t x
  | item (hx : x ∈ xs) : Edge (.seq a) (ls xs) a x
  | first : Edge (.pair a b) (pair x y) a x
  | second : Edge (.pair a b) (pair x y) b y
  | inSome : Edge (.opt a) (present x) a x
  | retState : Edge (.reply a) (.node "specret_val" [s,v]) .t_state s
  | retValue : Edge (.reply a) (.node "specret_val" [s,v]) a v
  | abrupt : Edge (.reply a) (.node "specret_out" [o]) .t_out o
  | outState : Edge .t_out (.node "out_ter" [s,r]) .t_state s
  | outResult : Edge .t_out (.node "out_ter" [s,r]) .t_res r

inductive Path : Ty → T → Ty → T → Prop where
  | root : Path s x s x
  | step : Edge s x a y → Path a y b z → Path s x b z

structure Rep (s : Ty) (x : T) : Prop where
  read : ∀ {a y}, Path s x a y → y.ok = true ∧ Form a y

variable {s a : Ty} {x y : T}

theorem Rep.clean (r : Rep s x) : x.ok = true := (r.read .root).1
theorem Rep.form (r : Rep s x) : Form s x := (r.read .root).2

theorem Rep.child (r : Rep s x) (e : Edge s x a y) : Rep a y :=
  ⟨fun p => r.read (.step e p)⟩

theorem rep_iff : Rep s x ↔ x.ok = true ∧ Form s x ∧ ∀ {a y}, Edge s x a y → Rep a y := by
  constructor
  · exact fun h => ⟨h.clean, h.form, fun e => h.child e⟩
  · rintro ⟨ok, shape, children⟩
    constructor
    intro _ _ path
    cases path with
    | root => exact ⟨ok, shape⟩
    | step e p => exact (children e).read p

theorem Rep.int (n : Int) : Rep .t_int (.z n) := by
  apply rep_iff.mpr
  refine ⟨by simp [T.ok], ⟨n, rfl⟩, ?_⟩
  intro _ _ e
  cases e

theorem Rep.value (v : Objects.Value) : Rep .t_value (.val v) := by
  apply rep_iff.mpr
  refine ⟨by simp [T.ok], ⟨v, rfl⟩, ?_⟩
  intro _ _ e
  cases e

theorem Rep.attr (d : Objects.Descriptor) : Rep .t_attributes (.attr d) := by
  apply rep_iff.mpr
  refine ⟨by simp [T.ok], ⟨d, rfl⟩, ?_⟩
  intro _ _ e
  cases e

theorem wrong_record : (atom "ref").ok = true ∧ ¬ Rep .t_ref (atom "ref") := by
  refine ⟨by simp [atom,T.ok], fun h => ?_⟩
  have eq : (atom "ref").args.length = 3 := (show Tagged "ref" 3 _ from h.form).2
  contradiction

end JsProof.JSCert.Typed.SiteModel
