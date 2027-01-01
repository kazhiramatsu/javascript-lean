import FlowClassSpeciesChoice

/-! The null constructor and a null species have different meanings.
    Both lookups may throw and terminate the continuation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.SpeciesChoice
open Objects
open Objects.ArraySpecies (Ops ctorKey speciesKey normalize skip)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

def create (m : Methods S Q R) (ops : Ops S) (i n : Nat) : Code S Q R ObjectId :=
  next (m.isArray i) fun yes =>
    if yes then next (m.get i ctorKey) (via m ops n)
    else m.fresh n

theorem create_iff (ok : Models sys m ops) (i n) :
    Implements sys (create m ops i n) (fun h => ArraySpecies.create ops h i n) := by
  intro h a t
  refine chain
    (k := fun yes => if yes then next (m.get i ctorKey) (via m ops n) else m.fresh n)
    (g := fun yes u => if yes then (ops.get u i ctorKey).bind fun hit =>
      Outcome.bind hit fun ctor v => ArraySpecies.via ops v n ctor
      else ops.fresh u n)
    (ok.isArray i) ?_
  intro yes
  cases yes with
  | true => exact chain (ok.get i ctorKey) (fun ctor => via_iff ok n ctor)
  | false => exact ok.fresh n

theorem trace_iff {e : Expansion (Heap S) Q R} (ok : Models (plain e) m ops)
    {i n h result t} :
    VM.Trace e (VM.start (create m ops i n) h) (VM.start (.done result) t) ↔
      ArraySpecies.Creates ops h i n (result,t) :=
  (Implements.trace (create_iff ok i n)).trans ArraySpecies.create_iff

variable {i j n : Nat} {h s t u : Heap S} {out : Objects.Completion ObjectId}

theorem foreign (ok : Models sys m ops)
    (array : Runs sys (m.isArray i) h (.normal true) s)
    (ctor : Runs sys (m.get i ctorKey) s (.normal (.object j)) t)
    (away : skip ops t j = true) :
    Runs sys (create m ops i n) h out u ↔ Runs sys (m.fresh n) t out u := by
  rw [create_iff ok,ok.fresh]
  dsimp only
  rw [ArraySpecies.selected ((ok.isArray i).mp array)
    ((ok.get i ctorKey).mp ctor),ArraySpecies.via,ArraySpecies.lookup,ite_eq_left away]

theorem attempted (ok : Models sys m ops)
    (array : Runs sys (m.isArray i) h (.normal true) s)
    (ctor : Runs sys (m.get i ctorKey) s (.normal (.object j)) t)
    (here : skip ops t j = false) {x}
    (raises : Runs sys (m.get j speciesKey) t (.throwValue x) u) {last} :
    Runs sys (create m ops i n) h out last ↔ out = .throwValue x ∧ last = u := by
  rw [create_iff ok]
  dsimp only
  rw [ArraySpecies.selected ((ok.isArray i).mp array)
    ((ok.get i ctorKey).mp ctor),ArraySpecies.species_poisoned here
      ((ok.get j speciesKey).mp raises)]
  exact ⟨fun p => Prod.mk.inj (Option.some.inj p.symm),fun ⟨eq,st⟩ => by rw [eq,st]⟩

end JsProof.Flow.SpeciesChoice
