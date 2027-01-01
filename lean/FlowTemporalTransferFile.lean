import FlowTemporalTransferScript

/-!
The old Executed predicate fixes the exact final world and projects
away each intermediate label map. From any initial labels the Flow
program threads the actual map, and preserves the labels of every
pre-existing object. After hiding the final labels its outcomes
coincide with Executed, including its terminal receiver obligation.
Certification retains both arbitrary live worlds and the concrete
fixture under either Script mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTransferComposition
open Objects Objects.Temporal TemporalTransfer
open Values (Number Text)
open TemporalConstruct (Input)
open Objects.Temporal.Transfer (Method classify epoch ready suffix six)
open Objects.Temporal.ZoneString (Zone Verdict label)
open ISO.Bounds (zoneNS)
open GeneratorMeta (V key ascii)
open TemporalZone (Expected Form Action Zones)
open TemporalInvalid (Realm text)
open Flow (Runs)
open TemporalWorld (Machine ensure ensure_iff)
open TemporalZoneComposition (Models Plan Code Trace seq seq_iff bind_iff lift lift_iff lifted_step
  unchanged unchangedLabels chain Preserved Executes models_iff)
variable {S A : Type} {sys : Machine S} {w t u : World S} {i j : Nat} {n : Int}
  {zs zt zu : Zones} {r : Realm} {e : Endpoints} {strict : Bool} {global : Object}
  {x y : Text} {z : Zone} {m : Method} {v : Option Payload} {a : Action}
  {p : TemporalTransfer.Program} {b : Block} {name : String} {expected : Text}


def Execution (strict : Bool) (r : Realm) (e : Endpoints) (p : TemporalTransfer.Program)
    (w t : World S) : Prop :=
  ∀ (global : Object) (zs : Zones), ∃ zt,
    Trace (scriptCode strict global r e p) w zs () t zt ∧ Preserved w zs t zt

theorem execution_iff :
    Execution strict r e p w t ↔ Executed strict r e p w t := by
  constructor
  · intro all
    obtain ⟨_,ran,_⟩ := all {} (fun _ => none)
    exact (script_iff.sound ran).1
  · intro given global zs
    obtain ⟨zt,run⟩ := (script_iff (global:=global)).complete (zs:=zs) given
    exact ⟨zt,run,(script_iff.sound run).2⟩

def File (strict : Bool) (p : TemporalTransfer.Program) :=
  !p.rows.isEmpty = true ∧ ∀ {S : Type} {r : Realm} {e : Endpoints} {w : World S},
    Live r e p.method w → ∃ t, Execution strict r e p w t

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · rintro ⟨first,all⟩
    refine ⟨first,?_⟩
    intro S r e w live
    obtain ⟨t,run⟩ := all live
    exact ⟨t,execution_iff.mp run⟩
  · rintro ⟨first,all⟩
    refine ⟨first,?_⟩
    intro S r e w live
    obtain ⟨t,run⟩ := all live
    exact ⟨t,execution_iff.mpr run⟩

theorem concrete (ok : File strict p) :
    ∃ t, Execution strict (Fixture.realm p.method) Fixture.endpoints p (Fixture.world p.method) t :=
  ok.2 (Fixture.live _)

def Certified (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith TemporalTransfer.lexAll strict effective ts ∧
    TemporalTransfer.parse ts = some p ∧ File strict p ∧
    ∃ t, Execution strict (Fixture.realm p.method) Fixture.endpoints p (Fixture.world p.method) t

theorem certified_iff {effective : String} :
    Certified strict effective ↔ TemporalTransfer.Certified strict effective :=
  ⟨fun ⟨ts,p,lex,read,run,t,instanceRun⟩ =>
     ⟨ts,p,lex,read,file_iff.mp run,t,execution_iff.mp instanceRun⟩,
   fun ⟨ts,p,lex,read,run,t,instanceRun⟩ =>
     ⟨ts,p,lex,read,file_iff.mpr run,t,execution_iff.mpr instanceRun⟩⟩

theorem prove {src header body : String} {ts : TemporalTransfer.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TemporalTransfer.lexAll body = .ok ts) (parsed : TemporalTransfer.parse ts = some p)
    (ok : TemporalTransfer.check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have run := file_iff.mpr (TemporalTransfer.verified ok strict)
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,run,concrete run⟩

end JsProof.Test262.TemporalTransferComposition
