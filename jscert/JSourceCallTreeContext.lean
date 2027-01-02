import JSourceCallTreeWitness

/-!
Replacement in any operand position. An enclosing call can use extra
arguments, choose the first value, or return a constant. Its other
operands must still be accepted trees.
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

variable {first rest : List Text}

theorem spelling_append (xs ys : List Code) :
    spellings (xs ++ ys) = spellings xs ++ spellings ys := by
  induction xs with
  | nil => rfl
  | cons q xs ih => rw [List.cons_append,spellings,spellings,ih,List.cons_append]

theorem arguments_append (a : parseArgs first = some args) (b : parseArgs rest = some more) :
    parseArgs (first ++ rest) = some (args ++ more) := by
  obtain ⟨rfl,l⟩ := args_iff.mp a
  obtain ⟨rfl,r⟩ := args_iff.mp b
  apply args_iff.mpr
  refine ⟨(spelling_append _ _).symm,all_iff.mpr ?_⟩
  intro t mem
  exact (List.mem_append.mp mem).elim (all_iff.mp l t) (all_iff.mp r t)

theorem surround (fn : read source = some p) (a : parseArgs first = some args)
    (arg : parse text = some q) (b : parseArgs rest = some more)
    (small : (first ++ text :: rest).length ≤ 10^10) :
    parse (.call source (first ++ text :: rest)) = some (.call p (args ++ q :: more)) := by
  have tail : parseArgs (text :: rest) = some (q :: more) := by
    rw [parseArgs,arg,b]
    rfl
  simp only [parse,fn,ite_eq_left small,arguments_append a tail]
  rfl

theorem replace_arg (h : compare left right = some .equivalent)
    (ok : ¬ Rejected (.call source (first ++ left :: rest))) :
    compare (.call source (first ++ left :: rest)) (.call source (first ++ right :: rest)) =
      some .equivalent := by
  obtain ⟨q,r,l,b,_⟩ := pair h
  have agrees := (form_iff q r).mp ((checked l b).mp h)
  have valid : parse (.call source (first ++ left :: rest)) ≠ none :=
    fun bad => ok ((none_iff _).mp bad)
  unfold Ne at valid
  rw [call_none_iff] at valid
  obtain ⟨p,fn⟩ := Option.ne_none_iff_exists.mp (fun bad => valid (.inl bad))
  have small := Nat.le_of_not_gt (fun large => valid (.inr (.inl large)))
  have all : ∀ arg ∈ first ++ left :: rest, parse arg ≠ none :=
    fun arg mem bad => valid (.inr (.inr ((args_none_iff _).mpr ⟨arg,mem,bad⟩)))
  have a : parseArgs first ≠ none := by
    intro bad
    obtain ⟨arg,mem,hit⟩ := (args_none_iff _).mp bad
    exact all arg (List.mem_append_left _ mem) hit
  have z : parseArgs rest ≠ none := by
    intro bad
    obtain ⟨arg,mem,hit⟩ := (args_none_iff _).mp bad
    exact all arg (List.mem_append_right _ (.tail _ mem)) hit
  obtain ⟨args,initial⟩ := Option.ne_none_iff_exists.mp a
  obtain ⟨more,last⟩ := Option.ne_none_iff_exists.mp z
  have leftCall := surround fn.symm initial.symm l last.symm small
  have rightCall := surround fn.symm initial.symm b last.symm
    (by simpa only [List.length_append,List.length_cons] using small)
  rw [checked leftCall rightCall,form_iff]
  intro x
  cases args with
  | nil => exact congrArg p.output (agrees x)
  | cons f fs => rfl

inductive Place where
  | here
  | argument (src : String) (first : List Text) (inside : Place) (rest : List Text)

def plug (text : Text) : Place → Text
  | .here => text
  | .argument src first inside rest => .call src (first ++ plug text inside :: rest)

theorem congruence (h : compare left right = some .equivalent) (place : Place)
    (ok : ¬ Rejected (plug left place)) :
    compare (plug left place) (plug right place) = some .equivalent := by
  induction place with
  | here => exact h
  | argument _ _ _ _ ih =>
    exact replace_arg (ih (fun bad => ok (.operand (List.mem_append_right _ (.head _)) bad))) ok

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.spelling_append
#print axioms JsProof.JSCert.Source.CallTree.arguments_append
#print axioms JsProof.JSCert.Source.CallTree.surround
#print axioms JsProof.JSCert.Source.CallTree.replace_arg
#print axioms JsProof.JSCert.Source.CallTree.congruence
