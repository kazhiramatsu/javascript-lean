import Test262TemporalAccessorRun

/-!
Closed Temporal accessor Scripts. Every compatible initial world and
fresh Script global admits the execution. A concrete realm witnesses
the initial assumptions, also when there are no declarations.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAccessor
open Objects Objects.Temporal
open Projection (Scalar)
open Objects.Temporal.Options (ascii)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key str)
open Values (Text Number)

open TopLevel (Env)
open TopLevel.Constants (Declared Pending)
variable {p : Program}

def Executed (strict : Bool) (p : Program) (r : Realm) (global : Object)
    {S : Type} (w z : World S) :=
  ∃ e f, Declared strict (names p.rows) ⟨global,[]⟩ e ∧
    Pending e (names p.rows) ∧ Runs strict r p.site p.rows w e z f ∧
    w.extendsHeap z ∧ f.target = global

def Verified (strict : Bool) (p : Program) :=
  Checked p ∧ ∀ (S : Type) (r : Realm) (global : Object) (w : World S),
    Live r p.site w → ∃ z, Executed strict p r global w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  have h := checked ok
  refine ⟨h,?_⟩
  intro S r global w live
  obtain ⟨e,decl,target,pending,_⟩ := TopLevel.Constants.prepare
    (e := ⟨global,[]⟩) strict h.distinct (fun _ _ => rfl)
  obtain ⟨z,f,run,pres,keeps⟩ := runs strict live pending h.distinct h.cases
  exact ⟨z,e,f,decl,pending,run,pres,keeps.trans target⟩

theorem nonempty {strict : Bool} (ok : Verified strict p) :
    ∃ (r : Realm) (w z : World Unit), Live r p.site w ∧ Executed strict p r {} w z := by
  have live := Example.live p.site
  obtain ⟨z,execution⟩ := ok.2 Unit _ {} _ live
  exact ⟨_,_,z,live,execution⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalAccessor
