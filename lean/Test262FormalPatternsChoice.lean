import Test262FormalPatternsParams
import Test262FunctionResolutionLast

/-!
A Script may declare the same ordinary function name more than once. Retain only the last declaration of each name, including its formal parameter shape.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FormalPatterns
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open Destructuring (Reader Pattern)
open Destructuring.Read (take variableId)
open FunctionNew (Store deny)

open FunctionResolution.Last (select NoName latest)

abbrev Declaration := String × Params

/-- Conceptually traverse backwards and prepend each newly selected
declaration. The survivors are in initialization order. -/
def winners : List Declaration → List Declaration
  | [] => []
  | (x,p)::ds =>
    match select x ds with
    | none => (x,p) :: winners ds
    | some _ => winners ds

theorem chosen {x : String} {p : Params} {ds : List Declaration} :
    (x,p) ∈ winners ds ↔ select x ds = some p := by
  induction ds with
  | nil => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
  | cons d ds ih =>
    obtain ⟨y,q⟩ := d
    by_cases same : x = y
    · subst y
      cases seen : select x ds with
      | some r =>
        rw [winners,seen,select,seen]
        rw [seen] at ih
        exact ih
      | none =>
        rw [winners,seen,select,seen]
        change (x,p) ∈ (x,q)::winners ds ↔ (if x = x then some q else none) = some p
        rw [ite_eq_left rfl,List.mem_cons]
        constructor
        · rintro (eq|late)
          · cases eq;rfl
          exact nomatch seen.symm.trans (ih.mp late)
        intro eq
        cases eq;exact .inl rfl
    · have later : select x ((y,q)::ds) = select x ds := by
        rw [select]
        cases select x ds with
        | some _ => rfl
        | none => exact ite_eq_right same
      rw [winners,later]
      cases select y ds with
      | some _ => exact ih
      | none =>
        change (x,p) ∈ (y,q)::winners ds ↔ _
        rw [List.mem_cons]
        constructor
        · rintro (e|mem)
          · exact False.elim (same (congrArg Prod.fst e))
          exact ih.mp mem
        intro h; exact .inr (ih.mpr h)

theorem rightmost {x : String} {p : Params} {ds : List Declaration} :
    (x,p) ∈ winners ds ↔
      ∃ before after, ds = before ++ (x,p)::after ∧ NoName x after :=
  chosen.trans latest

theorem same_name {x : String} {p q : Params} {ds : List Declaration}
    (first : (x,p) ∈ winners ds) (second : (x,q) ∈ winners ds) : p = q :=
  Option.some.inj ((chosen.mp first).symm.trans (chosen.mp second))

theorem shadow {ds : List Declaration} {x : String} (early late : Params) :
    winners (ds ++ [(x,early),(x,late)]) = winners (ds ++ [(x,late)]) := by
  have unchanged (name : String) (cs : List Declaration) :
      select name (cs ++ [(x,early),(x,late)]) = select name (cs ++ [(x,late)]) := by
    induction cs with
    | nil =>
      change select name [(x,early),(x,late)] = select name [(x,late)]
      by_cases e : name = x
      · subst name
        have yes : select x [(x,late)] = some late := ite_eq_left rfl
        rw [select,yes]
      · have no : select name [(x,late)] = none := ite_eq_right e
        rw [select,no];exact ite_eq_right e
    | cons d tail ih =>
      obtain ⟨y,u⟩ := d
      rw [List.cons_append,List.cons_append]
      rw [select,ih]
      symm
      rw [select]
  induction ds with
  | nil =>
    have yes : select x [(x,late)] = some late := ite_eq_left rfl
    rw [List.nil_append,List.nil_append,winners,yes]
  | cons d tail ih =>
    obtain ⟨y,u⟩ := d
    rw [List.cons_append,List.cons_append]
    rw [winners,unchanged y tail]
    symm
    rw [winners]
    cases select y (tail ++ [(x,late)]) with
    | none => exact congrArg (List.cons (y,u)) ih.symm
    | some _ => exact ih.symm

end JsProof.Test262.FormalPatterns
