import JSourcePipelineAdaptiveExamples
import JSourceInvokeEval

/-!
Compile a finite list of strict unary exports to nested ES5 anonymous
function calls. The first export surrounds this, then each successive
export surrounds the preceding expression. Each declaration retains its
own source spelling as metadata. The typed syntax predicate imposes the
ECMAScript string bound separately on each retained spelling.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Nested
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

def utf16 (src : String) : Values.Text :=
  match (Binding.origin src).val with
  | .val (.primitive (.text word)) => word
  | _ => []

theorem origin (src : String) : (Binding.origin src).val = units (utf16 src) := rfl

theorem valid (src : String) : Values.Text.Valid (utf16 src) := by
  intro u mem
  obtain ⟨c,_,hit⟩ := List.mem_flatMap.mp mem
  have h : c.toNat < 1114112 := by
    have v := c.valid
    change c.toNat < 55296 ∨ 57343 < c.toNat ∧ c.toNat < 1114112 at v
    omega
  dsimp only at hit
  split at hit <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hit <;> omega

def fits (texts : List String) :=
  texts.all fun src => decide ((utf16 src).length ≤ 9007199254740991)

def Names (ps : List Package) :=
  ∀ p ∈ ps, Invariant.Name (Binding.origin p.text).val

theorem names_iff (a : Pipe.parse texts = some ps) : fits texts = true ↔ Names ps := by
  rw [fits,List.all_eq_true,(Pipe.parse_iff _ _).mp a]
  constructor
  · intro checked p mem
    have small := checked p.text (List.mem_map.mpr ⟨p,mem,rfl⟩)
    exact ⟨_,origin _,valid _,of_decide_eq_true small⟩
  · intro names text mem
    obtain ⟨p,here,rfl⟩ := List.mem_map.mp mem
    obtain ⟨u,eq,_,length⟩ := names p here
    have same : utf16 p.text = u := by
      change units (utf16 p.text) = units u at eq
      unfold units at eq
      cases eq
      rfl
    exact decide_eq_true (same.symm ▸ length)

def wrap (arg : E .t_expr) (p : Package) :=
  Invoke.immediate p.cmds (Binding.origin p.text) [arg]

def term (ps : List Package) := ps.foldl wrap F.expr_this_0

theorem snoc (ps : List Package) (p : Package) :
    term (ps ++ [p]) = wrap (term ps) p := by
  rw [term,List.foldl_append]
  rfl

theorem apply_snoc (ps : List Package) (p : Package) (x : Flow.Val) :
    Pipe.apply (ps ++ [p]) x = p.output (Pipe.apply ps x) := by
  rw [Pipe.apply_append]
  rfl

theorem by_outer {P : List Package → Prop} (base : P [])
    (step : ∀ ps p, P ps → P (ps ++ [p])) (ps : List Package) : P ps := by
  suffices ∀ xs, P (List.reverse xs) by simpa using this ps.reverse
  intro xs
  induction xs with
  | nil => exact base
  | cons p ps ih => rw [List.reverse_cons]; exact step _ _ ih

end JsProof.JSCert.Source.Nested

#print axioms JsProof.JSCert.Source.Nested.origin
#print axioms JsProof.JSCert.Source.Nested.valid
#print axioms JsProof.JSCert.Source.Nested.names_iff
#print axioms JsProof.JSCert.Source.Nested.snoc
#print axioms JsProof.JSCert.Source.Nested.apply_snoc
#print axioms JsProof.JSCert.Source.Nested.by_outer
