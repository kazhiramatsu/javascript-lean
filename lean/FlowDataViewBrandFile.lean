import FlowDataViewBrandScript

/-!
Accept exactly the same sources and targets as the existing reader.
The stronger file witness records the number of assertions and that
all conversion plans leave their state intact on every rejected call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewBrandComposition
open Objects Objects.DataViews Flow.Linear DataViewBrand
open TypedArrayBrands (Atom Store V)
open TypedArrayBrandComposition (atom atom_eq declare declare_eq)
open DataViewFlow (Trace scriptPlan)
variable {h t u : Store} {s : Statement} {es : List V} {out : Option V}
  {target : Target} {xs ys : List Statement} {p : DataViewBrand.Program}
  {strict : Bool} {v : V}


structure File (p : DataViewBrand.Program) (es : List V) (last : Store) : Prop where
  binding : p.target.Registered
  nonempty : p.statements.any tested = true
  execution : Trace (program p) {} es last
  count : es.length = (p.statements.filter tested).length
  rejects : ∀ v ∈ es, ∃ u, DataViews.read (DataViewTable.slots u) v = none ∧ Rejected u v p.target

theorem file_iff : File p es t ↔ Verified p es t := by
  constructor
  · intro ok
    exact ⟨ok.binding,ok.nonempty,script_iff.mp ok.execution⟩
  · intro ok
    have ran := script_iff.mpr ok.execution
    exact ⟨ok.binding,ok.nonempty,ran,ok.execution.count,fun _ => rejected ran⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p events last, Arrow.Lexed strict effective ts ∧ parse ts = some p ∧ File p events last

theorem pass_iff {effective : String} :
    Pass strict effective ↔ DataViewBrand.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl file_iff)

theorem pass {src header body : String} {ts : Arrow.Tokens} {program : DataViewBrand.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : Arrow.lexAll body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨_,_,done⟩ := verified_iff.mp ok
  exact ⟨_,_,_,_,Arrow.lexed bind comment tokens strict,parsed,file_iff.mpr done⟩

end JsProof.Test262.DataViewBrandComposition
