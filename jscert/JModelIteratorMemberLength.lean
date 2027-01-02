import JModelIteratorMemberSpecies

/-!
Run the writable length trial on the array prototype. Read back the temporary length, restore the old value and try deleting it. A failed length conversion cannot bypass the trial.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorMembersClient
open Test262 Objects AsyncMachine
open GeneratorMeta (V key flag num Probe World)
open Flow.Linear (Code effect insist fetch)

open IteratorMembers (Site arrayId protoId speciesKey getterId speciesDesc invoke world
  fromSpecies newThis Reads)
open Flow.Linear (Cell emit)

open Assign (lengthKey)
open IteratorMembers (proto changed Trial)
abbrev original := IteratorMembers.start

def resize (old n : Nat) : Code World Unit :=
  .read fun h => fetch (h.heap.node protoId) fun o =>
    let r := Arrays.resize o old n
    .write {h with heap := h.heap.setNode protoId r.2} (insist r.1 (.done ()))

theorem resized {s : World} {o p : Object} {old n : Nat}
    (owner : s.heap.node protoId = some o) (yes : Arrays.resize o old n = (true,p)) :
    Ends (resize old n) s () {s with heap := s.heap.setNode protoId p} := by
  rw [resize,relation,Flow.Runs.read_iff,owner,fetch,yes]
  exact .write .done

def length (x : Values.Datum) (n : Nat) : Code World Unit :=
  (demand protoId lengthKey (.primitive x)).bind fun _ =>
    .read fun h =>
      fetch ((h.heap.node protoId).bind fun o => o.own lengthKey) fun d =>
        insist (!d.enumerable) <|
        insist (decide (0 < n)) <|
        insist (decide (Arrays.asLength (.ofNat n) = some n)) <|
          (resize 0 n).bind fun _ =>
            (demand protoId lengthKey (num n)).bind fun _ =>
              (resize n 0).bind fun _ => erase protoId lengthKey false

theorem length_run {x : Values.Datum} {n : Nat} {t : World}
    (ok : Trial x n t) : Ends (length x n) original () t := by
  rw [length,AsyncMachine.bind]
  refine ⟨(),original,(demand_iff ok.observed).mpr ⟨rfl,rfl⟩,relation.mpr (.read ?_)⟩
  change Flow.Runs _ (insist true _) _ _ _
  rw [← relation,checked]
  refine ⟨rfl,checked.mpr ⟨decide_eq_true ok.distinct,
    checked.mpr ⟨decide_eq_true ok.converted,AsyncMachine.bind.mpr
      ⟨(),changed n,resized ok.owner ok.grew,AsyncMachine.bind.mpr
        ⟨(),changed n,(demand_iff ok.verified).mpr ⟨rfl,rfl⟩,AsyncMachine.bind.mpr
          ⟨(),original,resized ok.written ok.restored,?_⟩⟩⟩⟩⟩⟩
  have err := erased (s:=original) ok.permanent
  rw [ok.final] at err ⊢
  exact err

theorem length_iff {x : Values.Datum} {n : Nat} {t : World} :
    Ends (length x n) original () t ↔ IteratorMembers.lengthTest x n = some t := by
  refine ⟨?_,fun ok => length_run (IteratorMembers.checked_length ok)⟩
  intro ran
  obtain ⟨⟨⟩,_,seen,more⟩ := AsyncMachine.bind.mp ran
  have read : Reads original protoId lengthKey (num 0) := get_iff.mpr rfl
  obtain ⟨value,rfl⟩ := (demand_iff read).mp seen
  have eq : x = .number (.ofNat 0) := Objects.Value.primitive.inj value.symm
  cases eq
  have info := Flow.Runs.read_iff.mp (relation.mp more)
  change Flow.Runs _ (insist true _) _ _ _ at info
  obtain ⟨valid,tail⟩ := checked.mp (checked.mp (relation.mpr info)).2
  obtain ⟨converted,_⟩ := checked.mp tail
  have pos : 0 < n := of_decide_eq_true valid
  have bound := ((Arrays.asLength_iff _ n).mp (of_decide_eq_true converted)).1
  have same := (AsyncMachine.unique ran (length_run (IteratorMembers.tested_length pos bound))).2
  rw [same,IteratorMembers.lengthTest,ite_eq_left ⟨rfl,pos,bound⟩]

end JsProof.JSCert.Registered.IteratorMembersClient
