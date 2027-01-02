import JModelArraySource
import Test262ArrayConcatAccess
import Test262ArrayConcatSparse

/-!
Sequential observations on the same objects. The second accessor log
is fresh and the second sparse length is written to the original receiver.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.ConcatPhases
open Test262 ArraySegment
open IteratorCells (Memory)
open IteratorCells.Id (global)
open ArrayConcatItems (Reads)
open ArrayThis (checkedField checked_get)
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

namespace Logs
open ArrayConcatAccess

def visit (names : Names) (log : Nat) (test : Check) : Part Memory :=
  thenNext (update (install test.site) (Installed test.site) (fun ok => installed ok))
    (deliver (concat log names test.site) (Ordered log names test.site) (fun ok => ordered ok)
      fun j => gate (fun h => checkedField h global callsKey (.object log))
        (fun h => Reads h global callsKey (.object log)) (fun ok => checked_get ok)
        (update (observe test j) (Observed test j) (fun ok => observed ok)))

theorem phase_iff {names log test h z} :
    (visit names log test).seen h z ↔ Phase names log test h z := by
  constructor
  · rintro ⟨t,start,j,u,hit,l,r⟩; exact ⟨t,j,u,start,hit,l,r⟩
  · rintro ⟨t,j,u,start,hit,l,r⟩; exact ⟨t,start,j,u,hit,l,r⟩

def pair (p : ArrayConcatAccess.Program) : Part Memory :=
  thenNext (visit p.labels firstLog p.first) <| atState fun h =>
    gate (fun _ => decide (firstLog ≠ h.nodes.length)) (fun _ => firstLog ≠ h.nodes.length)
      (fun ok => of_decide_eq_true ok)
      (thenNext (update nextLog NextLog (fun ok => reset ok)) (visit p.labels h.nodes.length p.second))

theorem observations {p : ArrayConcatAccess.Program} {z} :
    (pair p).seen initial z ↔ p.Completed z := by
  constructor
  · rintro ⟨t,before,different,u,fresh,after⟩
    exact ⟨t,u,phase_iff.mp before,different,fresh,phase_iff.mp after⟩
  · rintro ⟨t,u,before,different,fresh,after⟩
    exact ⟨t,phase_iff.mpr before,different,u,fresh,phase_iff.mpr after⟩

theorem trace {p : ArrayConcatAccess.Program} {z} :
    Trace (pair p) initial z ↔ p.run = some z :=
  trace_iff

theorem replay (p : ArrayConcatAccess.Program) (ok : verify p = true) :
    Replay (some initial) (pair p) := by
  unfold verify at ok
  cases hit : p.run with
  | none => rw [hit] at ok; cases ok
  | some z => exact checked_at hit

theorem file :
    Pass mode src ↔ Accepted sys s lexAll parse mode src
      (fun p => ∃ z, (pair p).seen initial z) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => exists_congr fun _ => observations.symm

end Logs

namespace Sparse
open ArrayConcatSparse
open ArrayConcatItems (symbolCtor spread spreadKey)
open GeneratorMeta (num flag key)

def assign (k : Objects.Key) (v : Objects.Value) : Part Memory :=
  ArraySegment.update (fun h => ArrayConcatSparse.update h k v)
    (fun h => Updated h k v) (fun ok => updated ok)

def pair (p : ArrayConcatSparse.Program) : Part Memory :=
  thenNext (assign spreadKey (flag true)) <|
  thenNext (ArraySegment.update p.first p.First (fun ok => first ok)) <|
  thenNext (assign Objects.Assign.lengthKey (num p.updated))
    (ArraySegment.update p.last p.Last (fun ok => last ok))

theorem observations {p : ArrayConcatSparse.Program} {z} :
    (pair p).seen p.initial z ↔ p.Completed z := by
  constructor
  · rintro ⟨t,a,u,b,v,c,d⟩
    exact ⟨checked_get rfl,t,u,v,a,b,c,d⟩
  · rintro ⟨_,t,u,v,a,b,c,d⟩
    exact ⟨t,a,u,b,v,c,d⟩

theorem trace {p : ArrayConcatSparse.Program} {z} :
    Trace (pair p) p.initial z ↔ p.run = some z :=
  trace_iff

theorem replay (p : ArrayConcatSparse.Program) (ok : verify p = true) :
    Replay (some p.initial) (pair p) := by
  unfold verify at ok
  cases hit : p.run with
  | none => rw [hit] at ok; cases ok
  | some z => exact checked_at hit

theorem file :
    Pass mode src ↔ Accepted sys s lexAll parse mode src
      (fun p => ∃ z, (pair p).seen p.initial z) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => exists_congr fun _ => observations.symm

end Sparse
end JsProof.JSCert.Registered.ConcatPhases
