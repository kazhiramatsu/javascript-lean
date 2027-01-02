import JModelJSONRawCall
import JModelJSONSeries
import Test262JSONRawShape

/-!
The admitted observation follows from an allocated frozen node at the
actual input spelling. Conversely the final Get identifies that spelling.
The name and symbol arrays allocate in order, after the raw object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONRawShapeFile
open Test262 JSONRawShape Objects
open Objects.JSONRaw (Coherent frozen)
open AsyncMachine (Ends)

def AppendArrays (s u : Objects.JSONRaw.State) :=
  Ends (ImmutableMachine.put (fun h => some (names h))) s () (names s) ∧
  Ends (ImmutableMachine.put (fun h => some (symbols h))) (names s) () u

theorem arrays {s u} : AppendArrays s u ↔ u = symbols (names s) := by
  rw [AppendArrays,ImmutableMachine.update,ImmutableMachine.update,Option.some.injEq]
  exact ⟨fun h => (Option.some.inj h.2).symm, fun eq => ⟨rfl,congrArg some eq.symm⟩⟩

def Move (o : Observer) (e : Example) (s u : Objects.JSONRaw.State) :=
  o = standard ∧ ∃ i t, JSONRawCall.Call s e.input (.made i t) ∧
    t.node i = some (frozen e.expected) ∧ AppendArrays t u

theorem spelling {s a i t expected} (ran : JSONRawCall.Call s a (.made i t))
    (ok : Observed t i expected) : t.node i = some (frozen expected) := by
  cases ran with
  | made _ _ _ _ alloc =>
    have made := (JSONRawAllocate.fresh alloc).2.1
    have observed := JSONRawShape.observed made
    have eq := (get_iff.mp (observed.get JSONReviver.noGetters)).symm.trans
      (get_iff.mp (ok.get JSONReviver.noGetters))
    unfold Objects.JSONRaw.value at eq
    cases eq
    exact made

theorem faithful {s e o t} (valid : Coherent s) (ran : Move o e s t) :
    JSONRawShape.Step o s e t := by
  obtain ⟨standard,i,h,call,node,add⟩ := ran
  refine ⟨standard,⟨_,_,JSONRawCall.call.mp call,JSONRawShape.observed node,arrays.mp add⟩,?_⟩
  rw [arrays.mp add]
  cases call with
  | made _ _ _ _ heap =>
    rename_i xs _ _ _ _ _ _
    have keep := Objects.JSONRaw.preserves valid xs
    rw [JSONRawAllocate.built.mp heap] at keep
    exact Objects.JSONRaw.unchanged (Objects.JSONRaw.unchanged keep _) _

theorem sequence {s xs t o} (valid : Coherent s) :
    JSONSeries.Trace (Move o) s xs t ↔ Sequence o s xs t := by
  constructor
  · intro h
    induction h with
    | done => exact .nil
    | step first _ rest =>
      have ok := faithful valid first
      exact .cons ok (rest ok.coherent)
  · intro h
    clear valid
    induction h with
    | nil => exact .done
    | cons first _ rest =>
      obtain ⟨i,u,call,obs,endEq⟩ := first.fresh
      exact .step ⟨first.matchesBody,i,u,JSONRawCall.call.mpr call,
        spelling (JSONRawCall.call.mpr call) obs,arrays.mpr endEq⟩ rest

def Evidence (p : JSONRawShape.Program) :=
  JSONSeries.Covered (Move p.observer) Test262.JSONRaw.initial p.examples

theorem evidence_iff {p} : Evidence p ↔ Verified p :=
  exists_congr fun _ => sequence (Objects.JSONRaw.empty _)

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONRawShape.Pass strict src ↔ Accepted sys s JSONRawShape.lexAll JSONRawShape.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mp d⟩⟩

end JsProof.JSCert.Registered.JSONRawShapeFile
