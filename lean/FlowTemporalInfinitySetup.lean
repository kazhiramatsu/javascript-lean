import Test262TemporalInfinity
import FlowTemporalInvalidBinding
import FlowTemporalFieldsBag

/-!
Bind the receiver once, and optionally materialize the source record
used by every spread. Both steps preserve the symbol supply.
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

open TemporalInvalidComposition (setup_iff setup_preserves)

def bindBag (r : TemporalInvalid.Realm) (p : TemporalInfinity.Program) : Code S ObjectId :=
  match p.base with
  | none => .done 0
  | some _ => TemporalFields.build r p.values

theorem bind_iff : Runs sys (bindBag r p) w j t ↔ Binding r p w j t := by
  rw [bindBag]
  constructor
  · intro ran
    cases h : p.base with
    | none => rw [h] at ran; cases ran; exact .skip h
    | some data =>
      rw [h] at ran
      have eq : p.base = some p.values := by rw [Program.values,h]; rfl
      exact .create eq (TemporalFields.build_iff.mp ran)
  · intro h
    cases h with
    | skip no => rw [no]; exact .done
    | create yes made => rw [yes]; exact TemporalFields.build_iff.mpr made

def prepare (r : TemporalInvalid.Realm) (p : TemporalInfinity.Program) :
    Code S (ObjectId × ObjectId) :=
  (TemporalInvalidComposition.setup r p.binding).bind fun i =>
  (bindBag r p).bind fun j => .done (i,j)

theorem prepare_iff : Runs sys (prepare r p) w (i,j) u ↔ Setup r p w i j u := by
  rw [prepare,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,start,next⟩
    obtain ⟨_,_,bound,done⟩ := Runs.bind_iff.mp next
    cases done
    exact ⟨_,setup_iff.mp start,bind_iff.mp bound⟩
  · rintro ⟨_,start,init⟩
    exact ⟨_,_,setup_iff.mpr start,Runs.bind (bind_iff.mpr init) .done⟩

theorem setup_symbols {binding : Option TemporalInvalid.Fixture}
    (h : TemporalInvalid.Setup r w binding i t) : t.symbol = w.symbol := by
  cases h with
  | empty => rfl
  | bind made =>
    obtain ⟨_,_,_,created,valid⟩ := made
    rw [World.create,valid.1] at created
    cases created; rfl

theorem prepare_state (ok : Setup r p w i j u) :
    w.extendsHeap u ∧ u.symbol = w.symbol := by
  obtain ⟨_,start,init⟩ := ok
  cases init with
  | skip => exact ⟨setup_preserves start,setup_symbols start⟩
  | create _ made =>
    refine ⟨World.append (setup_preserves start) (TemporalFields.retained made).1,?_⟩
    rw [made.2.2]
    have unchanged := setup_symbols start
    exact unchanged

theorem context (init : Initial r sym p w) (ok : Checked p) (made : Setup r p w i j u) :
    Context r sym p i j u := by
  obtain ⟨_,_,_,set,ctx,_⟩ := setup init ok
  obtain ⟨eq,rfl⟩ := TemporalWorld.deterministic (sys := TemporalWorld.system)
    (prepare_iff.mpr made) (prepare_iff.mpr set)
  cases eq; exact ctx

end JsProof.Test262.TemporalInfinityComposition
