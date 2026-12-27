import Test262DataViewAccessProperties

/-! Complete no-helper and descriptor-helper Script profiles. Each
positive proof fixes the required helper flag from the parsed program. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewAccess
open Objects.DataViews

def check : Program → Bool
  | .rejected _ _ expected => decide (Failure.brand.error = expected)
  | .shared p => DataViewBrand.check p
  | .inspect _ setter ty => setter && decide (ty = Assignments.ascii "function")
  | .metadata target prop c => (c.statement target prop).check [signature target]
  | .tag text c => checkTag text c

def Passed : Program → Prop
  | .rejected g bare expected => Rejected g bare expected
  | .shared p => ∃ events last, DataViewBrand.Verified p events last
  | .inspect g setter ty => Inspected g setter ty
  | .metadata target prop c => Bound target ∧ (c.statement target prop).normal [signature target]
  | .tag text c => Tagged text c

theorem passed_iff : check p = true ↔ Passed p := by
  cases p with
  | rejected => exact rejected_iff
  | shared => exact DataViewBrand.verified_iff
  | inspect => exact inspected_iff
  | metadata => exact metadata_iff
  | tag => exact tagged_iff

def Pass (helper : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ p.helper = helper ∧ Passed p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {helper : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (uses : program.helper = helper) (ok : check program = true)
    (strict : Bool) : Pass helper strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,uses,passed_iff.mp ok⟩

end JsProof.Test262.DataViewAccess
