import FlowTemporalZoneBagCanonical
import FlowTemporalZoneBagLabels

/-!
The acceptance equivalence is at File and Certified, including the
live-world quantifier and concrete fixture. The new execution uses
the actual sequence of allocations and label updates. Every such
trace projects to a legacy execution at the very same final world.
The converse reconstructs a fresh trace from successful operations
on the unbranded fixture. It need not reproduce unobserved changes
admitted by the old World.Created relation, as witness demonstrates.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneBagComposition
open Objects Objects.Temporal TemporalZoneBag
open Values (Number Text)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Bag Atom Stored Access Clean)
open TemporalInvalid (Realm Site Live text)
open ZoneString (Zone label Verdict)
open ISO.Bounds (zoneNS)
open TemporalZone (Expected Form Zones)
open TemporalTransfer (Bound Output record)
open TemporalZoneComposition (Models Plan Code Trace seq seq_iff bind_iff lift lift_iff lifted_step
  unchanged unchangedLabels chain Preserved Executes models_iff)
open TemporalWorld (Machine ensure ensure_iff)
open Flow (Runs)
variable {S A T : Type} {sys : Machine S} {w u t h : World S} {r : Realm} {strict : Bool}
  {zs zt zu : Zones} {global : Object} {k : TemporalZoneBag.Kind} {x : Text} {z : Zone} {d : Civil}
  {i j l : ObjectId} {a : Item} {b : Option Point} {p : Point} {n : Int}
  {g : Block} {q : Group} {prog : TemporalZoneBag.Program} {choice : Verdict}
  {goal : TemporalZoneBag.Goal} {enabled rev : Bool} {dur : Duration}
open TemporalTransferComposition (binding binding_iff reads)
open TemporalInfinity (Series Sequence)
open TemporalZoneComposition (Loop)
variable {v : Option Point}
variable {w₀ u₀ t₀ : World T} {r₀ : Realm} {i₀ j₀ : ObjectId} {mode : Bool}


def Execution (strict : Bool) (r : Realm) (p : TemporalZoneBag.Program) (w : World S) :=
  ∀ (global : Object) (zs : Zones), ∃ t zt,
    Trace (groups strict global r p.kind p.groups) w zs () t zt ∧ Preserved w zs t zt

def File (strict : Bool) (p : TemporalZoneBag.Program) :=
  !p.groups.isEmpty = true ∧ ∀ {S : Type} {r : Realm} {w : World S},
    State r p.kind w → Execution strict r p w

theorem run_project (h : Execution strict r prog w) : ∃ t, Executed strict r prog w t := by
  obtain ⟨t,zt,ran,_⟩ := h {} (fun _ => none)
  exact ⟨t,(project ran).1⟩

theorem construct {t : World Unit} (nonempty : !prog.groups.isEmpty = true)
    (old : Executed mode realm prog (world prog.kind) t) : File strict prog := by
  refine ⟨nonempty,?_⟩
  intro S r w live global zs
  obtain ⟨t,zt,ran,_,keep⟩ := canonical (strict:=strict) (global:=global)
    (zs:=zs) live (bare _) old
  exact ⟨t,zt,ran,keep⟩

theorem file_iff : File strict prog ↔ Verified strict prog := by
  constructor
  · rintro ⟨data,all⟩
    refine ⟨data,?_⟩
    intro S r w live
    exact run_project (all live)
  · intro ok
    obtain ⟨_,run⟩ := TemporalZoneBag.realized ok
    exact construct ok.1 run

theorem concrete (h : File strict prog) : Execution strict realm prog (world prog.kind) :=
  h.2 (TemporalZoneBag.live _)

def Certified (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith TemporalZoneBag.lexAll strict effective ts ∧
    TemporalZoneBag.parse ts = some p ∧ File strict p ∧ Execution strict realm p (world p.kind)

theorem certified_iff {effective : String} :
    Certified strict effective ↔ TemporalZoneBag.Certified strict effective :=
  ⟨fun ⟨ts,p,lex,read,run,instanceRun⟩ =>
     ⟨ts,p,lex,read,file_iff.mp run,run_project instanceRun⟩,
   fun ⟨ts,p,lex,read,run,_,instanceRun⟩ =>
     ⟨ts,p,lex,read,construct run.1 instanceRun,concrete (construct run.1 instanceRun)⟩⟩

theorem prove {src header body : String} {ts : TemporalZoneBag.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TemporalZoneBag.lexAll body = .ok ts) (parsed : TemporalZoneBag.parse ts = some prog)
    (ok : TemporalZoneBag.check prog = true) (strict : Bool) : Certified strict (script strict src) := by
  have run := file_iff.mpr (TemporalZoneBag.verified ok strict)
  exact ⟨ts,prog,lexedWith _ bind comment tokens strict,parsed,run,concrete run⟩

end JsProof.Test262.TemporalZoneBagComposition
