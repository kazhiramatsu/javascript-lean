import FlowResizeFloatRun

/-! Check all borrowed searches for every admitted write history.
The ordinary constructor run also supplies a concrete memory image. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.ResizeFloat
open IteratorFloat (Tokens lexAll parse verify constructors)
open TypedArrayFamily (Visits visits_iff)
open Objects.TypedArrays (Element)
variable {p : IteratorFloat.Program} {e : Element} {le : Bool}

def Completed (p : IteratorFloat.Program) (le : Bool) (e : Element) :=
  Initialized p le e ∧ Every p e le (fun h => Observed p e le h p.checks)

theorem completed_iff : Completed p le e ↔ IteratorFloat.Completed p le e := by
  have law := every_iff (p:=p) (e:=e) (le:=le)
    (left:=fun h => Observed p e le h p.checks)
    (right:=fun h => IteratorFloat.Observed p e le h p.checks) (fun _ => observed_iff)
  exact ⟨fun ⟨made,all⟩ => ⟨initialized_iff.mp made,law.mp all⟩,
    fun ok => ⟨initialized_iff.mpr ok.ordinary,law.mpr ok.choices⟩⟩

def Checked (p : IteratorFloat.Program) :=
  ∀ le enabled, Visits (Completed p le) (constructors enabled)

theorem checked_iff : Checked p ↔ IteratorFloat.Passed p :=
  ⟨fun ran le on => visits_iff.mpr fun e m => completed_iff.mp (visits_iff.mp (ran le on) e m),
    fun old le on => visits_iff.mpr fun e m => completed_iff.mpr (visits_iff.mp (old le on) e m)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ IteratorFloat.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (IteratorFloat.passBoth bind comment lex read checked mode)

end JsProof.Test262.ResizeFloat
