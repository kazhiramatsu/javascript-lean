import JModelArrayBoundaryPush
import Test262ArrayBoundaryProto

/-!
Starting from the installed empty intrinsic, mutation checks the whole
prototype chain and then uses the exotic indexed write. The successful
write determines the new length and all unaffected keys. The converse
recovers the index bound from the resulting array descriptor.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayBoundaryVM
open Objects Arrays Test262
open Test262.ArrayBoundary (Mutation resulting)
open Test262.ArrayCoercion (arrayProto array initial Memory objectProto)
open Objects.Assign (indexKey lengthKey)
open Flow.Linear (Code effect fetch)
variable {p : Mutation} {o : Object} {t : Memory}

def install (p : Mutation) : Code Memory Object :=
  .read fun h => fetch (h.node arrayProto) fun a =>
    fetch (lengthOf a) fun size =>
      let result := writeElement a size.1 size.2 (indexKey p.index) (.primitive p.value)
      if result.1 then .write (h.setNode arrayProto result.2) (.done result.2)
      else .blocked "array prototype index rejected"

def Updated (p : Mutation) (o : Object) :=
  p.index < maxLength ∧
  Trace (Flow.OrdinaryAccess.lookup arrayProto (indexKey p.index) initial.nodes.length)
    initial none initial ∧ Trace (install p) initial o (resulting o)

theorem install_iff : Trace (install p) initial o t ↔
    writeElement array 0 true (indexKey p.index) (.primitive p.value) = (true,o) ∧
    t = resulting o := by
  have obj : initial.node arrayProto = some array := rfl
  have empty : lengthOf array = some (0,true) := rfl
  rw [Trace,Flow.Linear.trace_iff,install,effect,obj,fetch,empty,fetch]
  dsimp only
  cases writeElement array 0 true (indexKey p.index) (.primitive p.value) with
  | mk yes new =>
    cases yes with
    | false => exact ⟨fun bad => (by cases bad),fun bad => by cases bad.1⟩
    | true =>
      constructor
      · intro ok
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
        exact ⟨rfl,rfl⟩
      · rintro ⟨eq,rfl⟩
        cases eq
        rfl

theorem updated_iff : Updated p o ↔ p.Effect o := by
  rw [Updated,Trace,Flow.VM.execution_iff,Flow.OrdinaryAccess.unchanged,
    and_iff_left rfl,← search_iff,install_iff,and_iff_left rfl]
  constructor
  · rintro ⟨valid,lookup,written⟩
    have index := indexKey_parses valid
    have len := write_length (index_ne_length index) (by rfl) written
    rw [eligible_iff.mpr ⟨_,index,Nat.zero_le _⟩,index] at len
    exact ⟨lookup,written,len,fun _ ne other => write_frame ne other written⟩
  · exact fun ok => ⟨length_bound ok.2.2.1,ok.1,ok.2.1⟩

theorem layout (ok : Updated p o) :
    o.prototype = some objectProto ∧
    o.own (indexKey p.index) = some (.fresh (.primitive p.value)) ∧
    lengthOf o = some (p.index+1,true) ∧
    ∀ q, q ≠ indexKey p.index → q ≠ lengthKey → o.own q = array.own q := by
  obtain ⟨empty,wrote,size,frame⟩ := updated_iff.mp ok
  have missing : array.own (indexKey p.index) = none := by
    have node : initial.node arrayProto = some array := rfl
    cases empty with
    | missing find miss _ | parent find miss _ _ =>
      cases Option.some.inj (node.symm.trans find)
      exact miss
  refine ⟨?_,?_,size,frame⟩
  · obtain ⟨d,_,either⟩ := write_changed wrote
    rcases either with ⟨_,rfl⟩ | ⟨_,_,_,_,rfl⟩ <;> rfl
  · rw [write_readback wrote,Object.replacement,missing]
    rfl

end JsProof.JSCert.Registered.ArrayBoundaryVM
