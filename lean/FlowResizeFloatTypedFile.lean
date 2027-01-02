import FlowResizeFloatTyped
import FlowResizeStableTyped

/-! Decoded agreement is a consequence of the per-image checks.
The caller supplies no separate equivalence of NaN encodings. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.ResizeFloat.Typed
open TypedRABFloat (Tokens lexAll parse verify)
open IteratorFloat (state blank constructors)
open TypedArrayFamily (Visits visits_iff)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes zeros)
open DataViewFlow (Trace)
variable {p : IteratorFloat.Program} {e : Element} {le : Bool} {h t : Bytes}

def Completed (p : IteratorFloat.Program) (le : Bool) (e : Element) :=
  Initialized p le e ∧
    (∀ h, Trace (ResizeStable.validate (state p.size e le h).record) ()
      (.normal (state p.size e le h).record) ()) ∧
    Every p e le (fun h => Results p e le h p.checks)

theorem agreement (ok : Completed p le e)
    (left : Written p.size e le blank zeros p.writes h)
    (right : Written p.size e le blank zeros p.writes t) {i : Nat} (inside : i < p.size) :
    (state p.size e le h).value i = (state p.size e le t).value i :=
  independent (ok.2.2 h left).1 (ok.2.2 t right).1 inside

theorem completed_iff : Completed p le e ↔ TypedRABFloat.Complete p le e := by
  have law := every_iff (p:=p) (e:=e) (le:=le)
    (left:=fun h => Results p e le h p.checks)
    (right:=fun h => TypedRABFloat.Performed p e le h p.checks) (fun _ => results_iff)
  constructor
  · intro ok
    exact ⟨initialized_iff.mp ok.1,fun b => ResizeStable.validate_iff.mp (ok.2.1 b),
      law.mp ok.2.2,fun _ _ first last _ live =>
        agreement ok (written_iff.mpr first) (written_iff.mpr last) live⟩
  · intro ok
    exact ⟨initialized_iff.mpr ok.ordinary,fun b => ResizeStable.validate_iff.mpr (ok.validated b),
      law.mpr ok.choices⟩

def Checked (p : IteratorFloat.Program) :=
  ∀ le enabled, Visits (Completed p le) (constructors enabled)

theorem checked_iff : Checked p ↔ TypedRABFloat.Passed p :=
  ⟨fun ran le on => visits_iff.mpr fun e m => completed_iff.mp (visits_iff.mp (ran le on) e m),
    fun old le on => visits_iff.mpr fun e m => completed_iff.mpr (visits_iff.mp (old le on) e m)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABFloat.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedRABFloat.passBoth bind comment lex read checked mode)

end JsProof.Test262.ResizeFloat.Typed
