import Test262RegExpCaseTableRead

/-! The body only creates fresh expressions and tests a primitive
argument. Its references cannot reach the table or the loop iterator.
Use the row projection in iteration order for every constructor call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpCaseTable
open Objects
open Values (Text)
open Iteration
open Iteration.BindTriple (Triple ops layout)
open RegExpCaseProbe (Site)
open TypedArrayBrands (Tokens Reader)

def Query.site (q : Query) (r : Row) : Site :=
  ⟨.plain,q.flags,r.field q.pattern,r.field q.subject,q.expected⟩

def Row.check (qs : List Query) (r : Row) := qs.all fun q => (q.site r).check

inductive Executed (qs : List Query) : List Row → Prop where
  | done : Executed qs []
  | more (bindings : r.items.Bound) (body : ∀ q ∈ qs, (q.site r).Passed)
      (rest : Executed qs rs) : Executed qs (r :: rs)

theorem calls (ok : Row.check qs r = true) : ∀ q ∈ qs, (q.site r).Passed := by
  induction qs with
  | nil => intro _ no;cases no
  | cons q qs ih =>
    obtain ⟨test,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro t mem
    cases mem with
    | head => exact RegExpCaseProbe.checked test
    | tail _ prior => exact ih tail t prior

theorem executed (ok : rows.all (Row.check qs) = true) : Executed qs rows := by
  induction rows with
  | nil => exact .done
  | cons r rs ih =>
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact .more (Iteration.BindTriple.bound _) (calls first) (ih tail)

def check (p : Program) := outer p.rows && p.rows.all (Row.check p.queries)

def Verified (p : Program) := Traversed p.rows ∧ Executed p.queries p.rows

theorem verified (ok : check p = true) : Verified p := by
  have a := Bool.and_eq_true_iff.mp ok
  exact ⟨traversed a.1,executed a.2⟩

end JsProof.Test262.RegExpCaseTable
