import FlowTemporalWrongScript
import Test262TemporalWrong

/-!
The original global, library, and printable assumptions are retained.
The history includes both tables in source order and the exact evolution
of the heap and symbol supply. The VM and the relational execution agree
for every initial and final world, including non-canonical input worlds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrongComposition
open Objects Objects.Temporal TemporalWrong
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Part Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open Like (Target Route)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v opt : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j fn getter ctor : ObjectId} {a : Attempt}
  {strict dynamic enabled : Bool} {p : TemporalWrong.Program} {g : Group}
  {route : Route} {target : Target} {k : Part} {fields : List Part} {fault : Fault}
  {xs ys : List Attempt} {vs : List V} {rows : List Row} {label : Text}


open TemporalFutureComposition (Growth)

def File (strict : Bool) (p : TemporalWrong.Program) :=
  Checked p ∧ ∀ (S : Type) (r : Realm) (e : TypeErrorInfo) (w : World S) (ctor getter fn : ObjectId),
    Global r e p.site w → Library w r p.path.target ctor getter → Printable w r fn →
      ∃ t, Trace (program strict r e p fn) w () t ∧ Growth w t (objectCount p) (symbolCount p)

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · rintro ⟨ok,all⟩
    refine ⟨ok,fun S r e w ctor getter fn live lib printer => ?_⟩
    obtain ⟨t,run,_⟩ := all S r e w ctor getter fn live lib printer
    exact ⟨t,executed_iff.mp run⟩
  · rintro ⟨ok,all⟩
    refine ⟨ok,fun S r e w ctor getter fn live lib printer => ?_⟩
    obtain ⟨t,done⟩ := all S r e w ctor getter fn live lib printer
    exact ⟨t,executed_iff.mpr done,growth (executed_iff.mpr done)⟩

theorem realized (ok : File strict p) :
    ∃ r e ctor getter fn, ∃ w t : World Unit, Global r e p.site w ∧
      Library w r p.path.target ctor getter ∧ Printable w r fn ∧
      Trace (program strict r e p fn) w () t ∧ Growth w t (objectCount p) (symbolCount p) := by
  obtain ⟨r,e,ctor,getter,fn,w,t,live,lib,printer,done⟩ := TemporalWrong.realized (file_iff.mp ok)
  exact ⟨r,e,ctor,getter,fn,w,t,live,lib,printer,executed_iff.mpr done,growth (executed_iff.mpr done)⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p

theorem pass_iff {effective : String} : Pass strict effective ↔ TemporalWrong.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl file_iff)

theorem pass {src header body : String} {ts : TemporalWrong.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,file_iff.mpr (verified ok strict)⟩

end JsProof.Test262.TemporalWrongComposition
