import JSourceCallTreeSwap

/-!
Recover the entire tree of accepted export spellings and its operand
positions from the generated typed expression. This property is about
the input expression. An execution can forget operand positions.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallTree
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

variable {q r : Code} {args more : List Code}
  {left right text : Text} {sources : List Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}

variable {g : Package} {f : E .t_expr}

theorem call_code (cfg : Input) (valid : Valid (.call p args)) :
    (expression (.call p args)).val =
      Invoke.syntaxTree p.cmds (Binding.origin p.text) (operands args) := by
  obtain ⟨n,alloc⟩ := Pipe.basis.state.allocation
  have entry := Nested.enter Pipe.basis alloc (x := .undef) (.primitive .undef)
  obtain ⟨_,h⟩ := evaluateArgs cfg entry valid.2.2
  exact Invoke.code p.cmds valid.1.clean h.ordered.code h.ordered.clean

theorem call_origin (cfg : Input) (valid : Valid (.call p args)) :
    ((((expression (.call p args)).val.atN 0).atN 2).atN 1) = (Binding.origin p.text).val := by
  rw [call_code cfg valid,Invoke.syntaxTree,Creation.syntaxTree,Binding.functionBody,
    (Binding.declarations p.cmds).body valid.1.clean]
  rfl

theorem call_operands (cfg : Input) (valid : Valid (.call p args)) :
    (((expression (.call p args)).val.atN 1).args) = (operands args).map Subtype.val := by
  rw [call_code cfg valid]
  rfl

theorem call_ne (cfg : Input) (valid : Valid (.call p args)) :
    (expression (.call p args)).val ≠ (expression .input).val := by
  rw [call_code cfg valid]
  change T.node _ _ ≠ F.expr_this_0.val
  rw [Nested.this_eq]
  exact fun h => (by decide : "expr_call" ≠ "expr_this") (congrArg T.tag h)

theorem recover (cfg : Input) :
    (∀ q, Valid q → ∀ r, Valid r →
      (expression q).val = (expression r).val → raw q = raw r) ∧
    (∀ args, AllValid args → ∀ more, AllValid more →
      (operands args).map Subtype.val = (operands more).map Subtype.val →
      spellings args = spellings more) := by
  refine mutual_induction ?_ ?_ ?_ ?_
  · intro _ r ok eq
    cases r with
    | input => rfl
    | call g args => exact False.elim (call_ne cfg ok eq.symm)
  · intro p args ih ok r valid eq
    cases r with
    | input => exact False.elim (call_ne cfg ok eq)
    | call g more =>
      have a := call_origin cfg ok
      have b := call_operands cfg ok
      rw [eq,call_origin cfg valid] at a
      rw [eq,call_operands cfg valid] at b
      rw [raw,raw,Nested.origin_injective a,ih ok.2.2 more valid.2.2 b.symm]
  · intro _ more _ eq
    cases more with
    | nil => rfl
    | cons _ _ => cases eq
  · intro q args first tail nonempty more valid eq
    cases more with
    | nil => cases eq
    | cons r rest =>
      rw [operands,operands,List.map_cons,List.map_cons,List.cons.injEq] at eq
      rw [spellings,spellings,first nonempty.1 _ valid.1 eq.1,tail nonempty.2 _ valid.2 eq.2]

theorem compile_injective (cfg : Input) (l : compile left = some e) (r : compile right = some f) :
    e.val = f.val ↔ left = right := by
  constructor
  · intro same
    obtain ⟨q,a,rfl⟩ := compile_iff.mp l
    obtain ⟨u,b,rfl⟩ := compile_iff.mp r
    obtain ⟨rfl,ok⟩ := parse_iff.mp a
    obtain ⟨rfl,valid⟩ := parse_iff.mp b
    exact (recover cfg).1 _ ok _ valid same
  · rintro rfl
    exact congrArg Subtype.val (Option.some.inj (l.symm.trans r))

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.call_code
#print axioms JsProof.JSCert.Source.CallTree.call_origin
#print axioms JsProof.JSCert.Source.CallTree.call_operands
#print axioms JsProof.JSCert.Source.CallTree.call_ne
#print axioms JsProof.JSCert.Source.CallTree.recover
#print axioms JsProof.JSCert.Source.CallTree.compile_injective
