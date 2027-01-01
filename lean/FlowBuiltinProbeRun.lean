import FlowBuiltinProbeAccessor

/-!
A BuiltinProbe place dispatches by its actual descriptor cell.
Writable trials restore their starting descriptor before deletion.
Frozen cells reject both update and deletion. The result relation
retains the exact final heap even when the source relation hides it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BuiltinProbeComposition
open Objects BuiltinProbe
open PropertyComposition (Code Invocation seq seq_iff)
open Flow (Runs)
variable {S : Type} {sys : Flow.System (Heap S) Invocation Unit} {call : Calls S}
  {i g : ObjectId} {k : Key} {p : Place} {h t u : Heap S} {o : Object}


def trial : Objects.Value := .primitive (.text ((bytes "unlikelyValue").map Char.toNat))

def helper (call : Calls S) (p : Place) : Code S :=
  match p.cell with
  | .data site fn =>
    PropertyComposition.probe call p.holder p.key (site.original fn) site.trial site.writable
  | .fixed ref => IntrinsicProbe.frozen call p.holder p.key (.object ref) trial
  | .accessor getter => accessor p.holder p.key getter

def Result (call : Calls S) (p : Place) (h t : Heap S) : Prop :=
  match p.cell with
  | .data site fn =>
    Properties.Probed call h p.holder p.key (site.original fn) site.trial site.writable t
  | .fixed ref => Constants.FrozenProbe call h p.holder p.key (.object ref) trial ∧ t = h
  | .accessor getter => Removed h p.holder p.key getter t

theorem helper_iff : Runs sys (helper call p) h () t ↔ Result call p h t := by
  rw [helper,Result]
  cases p.cell with
  | data => exact PropertyComposition.probe_iff
  | fixed => exact IntrinsicProbe.frozen_iff
  | accessor => exact accessor_iff

theorem effect_iff : (∃ t, Result call p h t) ↔ p.effect call h := by
  rw [Place.effect]
  cases cell : p.cell with
  | data site fn => exact exists_congr fun _ => by rw [Result,cell]
  | fixed ref =>
    constructor
    · rintro ⟨_,done⟩
      rw [Result,cell] at done
      exact done.1
    · intro done
      exact ⟨h,by rw [Result,cell];exact ⟨done,rfl⟩⟩
  | accessor getter =>
    exact (exists_congr fun _ => by rw [Result,cell]).trans removes

abbrev Expansion (S : Type) := Flow.Expansion (Heap S) Invocation Unit
def Trace (exp : Expansion S) (op : Code S) (h t : Heap S) :=
  Flow.VM.Trace exp (Flow.VM.start op h) (Flow.VM.start (.done ()) t)

variable {exp : Expansion S}

theorem trace_iff : Trace exp (helper call p) h t ↔ Result call p h t :=
  Flow.VM.execution_iff.trans helper_iff

theorem trace_effect : (∃ t, Trace exp (helper call p) h t) ↔ p.effect call h :=
  (exists_congr fun _ => trace_iff).trans effect_iff

theorem append {next : Code S} :
    Trace exp (seq (helper call p) next) h u ↔ ∃ t, Result call p h t ∧ Trace exp next t u := by
  rw [Trace,Flow.VM.execution_iff,seq_iff]
  exact exists_congr fun _ => and_congr helper_iff Flow.VM.execution_iff.symm

end JsProof.Test262.BuiltinProbeComposition
