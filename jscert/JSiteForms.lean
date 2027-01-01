import JSiteProject

namespace JsProof.JSCert.Typed.Total.Site
open Concrete SiteModel Objects Values
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem shapeInt (x : E .t_int) (h : Fits x) : ∃ i, x.val = .z i := Rep.form h
theorem shapeValue (x : E .t_value) (h : Fits x) : ∃ v, x.val = .val v := Rep.form h
theorem shapePrim (x : E .t_prim) (h : Fits x) : ∃ v, x.val = .val (.primitive v) := Rep.form h
theorem shapeData (x : E .t_attributes_data) (h : Fits x) :
    ∃ v w e c, x.val = .attr (.data v w e c) := Rep.form h
theorem shapeAccess (x : E .t_attributes_accessor) (h : Fits x) :
    ∃ g s e c, x.val = .attr (.accessor g s e c) := Rep.form h
theorem shapeAttr (x : E .t_attributes) (h : Fits x) : ∃ a, x.val = .attr a := Rep.form h
theorem shapeDesc (x : E .t_descriptor) (h : Fits x) : ∃ d, x.val = .fields d := Rep.form h
theorem shapeBool (x : E .t_bool) (h : Fits x) : ∃ b, x.val = flag b := Rep.form h
theorem shapeNumber (x : E .t_number) (h : Fits x) : ∃ n, x.val = num n := Rep.form h
theorem shapeString (x : E .t_string) (h : Fits x) : ∃ u, x.val = units u := Rep.form h
theorem shapeList {a : Ty} (x : E (.seq a)) (h : Fits x) : ∃ xs, x.val = ls xs := Rep.form h
theorem shapeState (x : E .t_state) (h : Fits x) :
    ∃ objs env i, x.val = .node "state" [objs, env, .z i] := Rep.form h

theorem shapeObj (x : E .t_object) (h : Fits x) : IsObj x.val := by
  obtain ⟨o,c,m,eq⟩ := (show ∃ o c m, x.val = .node "object" [.obj o, c, m] from Rep.form h)
  have clean := Rep.clean h
  rw [eq] at clean
  simp [T.ok] at clean
  exact ⟨o,c,m,eq,clean⟩

theorem widthRef (x : E .t_ref) (h : Fits x) : x.val.args.length = 3 :=
  (show Tagged "ref" 3 _ from Rep.form h).2
theorem widthRes (x : E .t_res) (h : Fits x) : x.val.args.length = 3 :=
  (show Tagged "res" 3 _ from Rep.form h).2
theorem widthContext (x : E .t_execution_ctx) (h : Fits x) : x.val.args.length = 4 :=
  (show Tagged "ctx" 4 _ from Rep.form h).2
theorem widthProgram (x : E .t_prog) (h : Fits x) : x.val.args.length = 2 :=
  (show Tagged "prog_intro" 2 _ from Rep.form h).2
theorem widthDecl (x : E .t_funcdecl) (h : Fits x) : x.val.args.length = 3 :=
  (show Tagged "funcdecl_intro" 3 _ from Rep.form h).2
theorem widthBody (x : E .t_funcbody) (h : Fits x) : x.val.args.length = 2 :=
  (show Tagged "funcbody_intro" 2 _ from Rep.form h).2
theorem widthState (x : E .t_state) (h : Fits x) : x.val.args.length = 3 := by
  obtain ⟨_, _, _, e⟩ := shapeState x h
  rw [e]
  rfl

theorem stateNext (x : E .t_state) (h : Fits x) : ∃ i, x.val.atN 2 = .z i := by
  obtain ⟨_, _, i, e⟩ := shapeState x h
  exact ⟨i, by rw [e]; rfl⟩

theorem widthLiteral (x : E .t_literal) (h : Fits x)
    (hnot : ¬ (x.val.tag == "literal_null") = true) : 0 < x.val.args.length := by
  rcases (show x.val = atom "literal_null" ∨ x.val.args.length = 1 from Rep.form h) with eq|eq
  · exact False.elim (hnot (by rw [eq]; rfl))
  · rw [eq]; decide

theorem widthOpt {a : Ty} (x : E (.opt a)) (h : Fits x)
    (hnot : ¬ (x.val == absent) = true) : 0 < x.val.args.length := by
  rcases (show x.val = absent ∨ ∃ v, x.val = present v from Rep.form h) with eq|⟨v,eq⟩
  · exact False.elim (hnot (by rw [eq]; rfl))
  · rw [eq]; exact Nat.zero_lt_succ 0

end JsProof.JSCert.Typed.Total.Site
