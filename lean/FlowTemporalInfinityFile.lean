import FlowTemporalInfinityRun

/-!
The source-level verdict agrees exactly with TemporalInfinity.Pass.
Under Checked and Initial the VM has an execution iff the original
relation has one (execution_exists_iff). Every VM trace projects to the
original relation at the same final world (original). The VM result is
unique, preserves all previously held nodes and slots, and leaves the
symbol supply unchanged (unique and preserves).

Equality of the sets of final worlds would be false. NumberHook.listen
observes heap nodes and a local log only. After the final observed trial
legacy_retag permits any symbol supply in the original output. The proof
strict_refinement gives an explicit, different final world accepted only
by the original relation, with identical heap and internal slots. The VM
chooses the actual function allocation at each monitored conversion,
making the post-state suitable for subsequent computations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInfinityComposition
open Objects Objects.Temporal TemporalInfinity
open TemporalInvalid (Site Live Ready)
open TemporalTypes (Part Bag)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open NumberHook (Hook Log)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {r : TemporalInvalid.Realm} {sym : SymbolId}
  {w t u z y d : World S} {i j b : ObjectId} {k : Part} {v : V}
  {more : List V} {a : Trial} {opt : Option Text} {p : TemporalInfinity.Program}
  {sign : Sign} {strict monitor : Bool}

def File (strict : Bool) (p : TemporalInfinity.Program) : Prop :=
  Checked p ∧ ∀ (S : Type) (r : TemporalInvalid.Realm) (sym : SymbolId) (w : World S),
    Initial r sym p w → ∃ t, Executes strict r sym p w t

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · rintro ⟨ok,run⟩
    exact ⟨ok,fun S r sym w init => (execution_exists_iff init ok).mp (run S r sym w init)⟩
  · rintro ⟨ok,run⟩
    exact ⟨ok,fun S r sym w init => (execution_exists_iff init ok).mpr (run S r sym w init)⟩

theorem check_sound (ok : check p = true) (strict : Bool) : File strict p :=
  file_iff.mpr (verified ok strict)

theorem realized (ok : File strict p) :
    ∃ r sym, ∃ w t : World Unit, Initial r sym p w ∧ Executes strict r sym p w t ∧
      Executed strict r sym p w t ∧ t.symbol = w.symbol := by
  obtain ⟨_,_,_,_,init,_⟩ := TemporalInfinity.realized (file_iff.mp ok)
  obtain ⟨_,h⟩ := ok.2 Unit _ _ _ init
  exact ⟨_,_,_,_,init,h,original init ok.1 h,(preserves h).2⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p

theorem pass_iff {effective : String} : Pass strict effective ↔ TemporalInfinity.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,check_sound ok strict⟩

end JsProof.Test262.TemporalInfinityComposition
