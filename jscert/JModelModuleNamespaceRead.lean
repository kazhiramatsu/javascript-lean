import JModelModuleUnit
import JModelModuleThisRequest

/-!
For a passive, non-thenable module, retain the observed host name and
file contents and project the evaluation order into a live-slot trace.
An export is read in that very environment. The claim tests a scalar
value, so a missing binding cannot masquerade as undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.NamespaceRead
open Test262
open DynamicArgument (Namespace Claim)
open Flow (System Runs)

variable {W Q R : Type} {sys : System W Q R} {s : W}
  {caller : String} {f : Modules.File} {m : Namespace} {key : String} {d : Values.Datum}

def Passive (sys : System W Q R) (s : W) (caller : String) (f : Modules.File)
    (m : Namespace) :=
  (DynamicArgument.host caller f).valid f.name = true ∧
    Runs sys (ModuleUnit.source f) s m.src s ∧ m.src.name = f.name ∧
    m.src.code.all (DynamicArgument.passive f.name) = true ∧
    ModuleLiveComposition.Evaluated [m.src] f.name m.slots ∧
    ModuleLive.lookup m.db f.name "then" = some .absent

theorem passive_iff : Passive sys s caller f m ↔ DynamicArgument.Loaded caller f m := by
  rw [Passive,ModuleUnit.source_iff,and_iff_left rfl,ModuleLiveComposition.evaluated_iff]
  exact ⟨fun ⟨a,b,c,d,⟨e,g⟩,h⟩ => ⟨a,b,c,d,e,g,h⟩,
    fun h => ⟨h.valid,h.sourceText,h.name,h.closed,⟨h.linked,h.evaluated⟩,h.noThen⟩⟩

def Scalar (m : Namespace) (key : String) (d : Values.Datum) :=
  Runs Flow.Linear.machine (DynamicArgumentComposition.read m ⟨key,d⟩)
    m.slots () m.slots

theorem scalar_iff : Scalar m key d ↔ m.read key = some (.value (.scalar d)) :=
  ThisRequest.read_iff.trans ThisRequest.agrees_iff

theorem unique {other : Values.Datum} (a : Scalar m key d) (b : Scalar m key other) :
    d = other := by
  have eq := (scalar_iff.mp a).symm.trans (scalar_iff.mp b)
  cases eq
  rfl

end JsProof.JSCert.Registered.NamespaceRead
