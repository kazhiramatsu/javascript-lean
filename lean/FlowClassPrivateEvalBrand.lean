import FlowClassPrivateEvalOpen

/-! A wrong-brand rejection requires an actual operation on an absent
    private slot. Syntax failures and dispatch errors cannot witness it. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.PrivateEval.DirectFlow
open Values Objects FreshFlow
open Flow (Runs)

variable {s t : Fresh.World} {a : Activation}

def expectMiss (owner : ObjectId) (req : Fresh.Request) : FreshFlow.Task Unit :=
  .read fun w =>
  if req.address.owner = owner ∧ findSlot w.heap req.address = none then
    (scopedCall (execute req)).bind fun
      | .typeError => .done ()
      | _ => .blocked "expected a private brand TypeError"
  else .blocked "expected an absent private slot"

theorem miss_iff {owner req} :
    Runs machine (expectMiss owner req) s () t ↔
      req.address.owner = owner ∧ findSlot s.heap req.address = none ∧ s = t := by
  rw [expectMiss,Runs.read_iff]
  split
  · rename_i miss
    rw [Runs.bind_iff]
    have no := Fresh.no_fallback (fs := s.functions) miss.2
    constructor
    · rintro ⟨_,_,first,last⟩
      obtain ⟨_,op,rfl⟩ := scoped_iff.mp first
      have eq := Option.some.inj (no.symm.trans ((execute_iff _ _).mp op))
      cases eq
      cases last
      exact ⟨miss.1,miss.2,rfl⟩
    · rintro ⟨_,_,rfl⟩
      exact ⟨_,_,scoped_iff.mpr ⟨_,(execute_iff _ _).mpr no,rfl⟩,.done⟩
  · rename_i mismatch
    exact ⟨fun bad => (by cases bad),fun h => False.elim (mismatch ⟨h.1,h.2.1⟩)⟩

def denied (a : Activation) : FreshFlow.Task Unit :=
  (instantiate a.code a.ctx.env false).bind fun
    | .execute false =>
      if a.code.target = .receiver then
        (prepare a.access a.ctx a.receiver a.args).bind (expectMiss a.ctx.owner)
      else .blocked "unexpected eval base"
    | _ => .blocked "eval entry failed before brand check"

theorem denied_iff : Runs machine (denied a) s () t ↔ a.Failed s ∧ s = t := by
  rw [denied,Runs.bind_iff]
  constructor
  · rintro ⟨entry,_,one,rest⟩
    obtain ⟨entered,rfl⟩ := instantiate_iff.mp one
    rcases entry with _|(_|_)
    · cases rest
    · dsimp only at rest
      split at rest
      · rename_i target
        obtain ⟨r,_,loaded,miss⟩ := Runs.bind_iff.mp rest
        obtain ⟨ready,rfl⟩ := prepare_iff.mp loaded
        obtain ⟨owner,absent,rfl⟩ := miss_iff.mp miss
        have allowed : a.enabled := ⟨entered,target⟩
        have out : a.eval s = some (.typeError,s) := by
          rw [Activation.eval,ite_eq_left allowed]
          exact Fresh.brand_error (prepared_iff.mp ready) absent
        have base : r.address.receiver = a.receiver := by
          obtain ⟨_,_,_,_,eq,_⟩ := ready
          exact (Option.some.inj eq).symm
        exact ⟨⟨Activation.ran out,out,r,ready,base,owner,absent⟩,rfl⟩
      · cases rest
    · cases rest
  · rintro ⟨⟨⟨⟨entered,target⟩,_,_⟩,_,_,ready,_,owner,missing⟩,rfl⟩
    refine ⟨_,_,instantiate_iff.mpr ⟨entered,rfl⟩,?_⟩
    dsimp only
    rw [ite_eq_left target]
    exact Runs.bind_iff.mpr ⟨_,_,prepare_iff.mpr ⟨ready,rfl⟩,
      miss_iff.mpr ⟨owner,missing,rfl⟩⟩

theorem denied_runs (ran : Runs machine (denied a) s () t) :
    Runs machine (run a) s .typeError t := by
  obtain ⟨failed,rfl⟩ := denied_iff.mp ran
  exact run_iff.mpr failed.1

end JsProof.Test262.Classes.PrivateEval.DirectFlow
