import Test262EnumerateProxyDispatch

/-!
An assertion expecting TypeError cannot pass by accident in the key-only
fragment. The defect is either a non-key item or an invalid raw key list.
An explicit throw is observed as the very object allocated by the trap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnumerateProxy
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open JsProof.Test262.Enumerate (API Input Atom Command World Context Trace)
variable {p : Program} {h : World} {c : Call} {api : API} {out : Trace} {r : Report}

def Defect (c : Call) : Prop :=
  c.result.convert = .typeError ∨
  ∃ xs o, c.result.convert = .normal xs ∧ c.after.node c.slots.target = some o ∧
    Proxies.honorsKeys o xs ≠ true

theorem Ready.failed (ok : Ready p h c) (api : API) (defect : Defect c) :
    c.invoke api = some ⟨.typeError,c.after,[.effect (.keys c.slots.proxy .typeError)]⟩ := by
  rcases defect with bad | ⟨xs,o,returned,node,bad⟩
  · exact ok.invalid api bad
  · exact ok.rejected api returned node bad

theorem Ready.typeError_iff (ok : Ready p h c) (onlyKeys : Objects.Enumerate.keyOnly api = true)
    (ran : c.invoke api = some out) : out.result = .typeError ↔ Defect c := by
  constructor
  · intro failure
    cases res : c.result.convert with
    | typeError => exact .inl res
    | throwValue err =>
      have eq := Option.some.inj (ran.symm.trans (ok.thrown api res))
      rw [eq] at failure
      cases failure
    | normal keys =>
      obtain ⟨o,_,post⟩ := ok.target
      cases check : Proxies.honorsKeys o keys with
      | false =>
        exact .inr ⟨keys,o,res,post,fun bad => Bool.false_ne_true (check.symm.trans bad)⟩
      | true =>
        obtain ⟨_,normal,_⟩ := ok.projected onlyKeys res post check ran
        rw [normal] at failure
        cases failure
  · intro defect
    rw [Option.some.inj (ran.symm.trans (ok.failed api defect))]

theorem Successful.caught (ran : Successful p r) (onlyKeys : Objects.Enumerate.keyOnly p.method = true)
    (claim : p.expected = .typeError) :
    Defect r.call ∧ r.trace = ⟨.typeError,r.call.after,
      [.effect (.keys r.call.slots.proxy .typeError)]⟩ ∧ r.finalState = r.call.after := by
  obtain ⟨h,_,ready,steps,done⟩ := ran
  have run : r.call.invoke p.method = some r.trace := Objects.Enumerate.run_iff.mpr steps
  rw [claim] at done
  unfold finish at done
  have actual : r.trace.result = .typeError := by
    cases res : r.trace.result <;> rw [res] at done
    · cases done
    · cases done
  have defect := (ready.typeError_iff onlyKeys run).mp actual
  have precise := Option.some.inj (run.symm.trans (ready.failed p.method defect))
  refine ⟨defect,precise,?_⟩
  rw [precise] at done
  exact (Option.some.inj done).symm

theorem Successful.raised (ran : Successful p r) (claim : p.expected = .raised) :
    ∃ id, r.call.result = .raised id ∧
      r.trace = ⟨.throwValue (.object id),r.call.after,
        [.effect (.keys r.call.slots.proxy (.throwValue (.object id)))]⟩ ∧
      r.finalState = r.call.after := by
  obtain ⟨h,_,ready,steps,done⟩ := ran
  have run : r.call.invoke p.method = some r.trace := Objects.Enumerate.run_iff.mpr steps
  rw [claim] at done
  unfold finish at done
  cases result : r.call.result with
  | array i vs =>
    cases res : r.trace.result with
    | normal _ | typeError => rw [res] at done; cases done
    | throwValue v =>
      cases v with
      | primitive _ | symbol _ => rw [res] at done; cases done
      | object _ => rw [res,result] at done; cases done
  | raised id =>
    have abrupt : r.call.result.convert = .throwValue (.object id) := by rw [result];rfl
    have precise := Option.some.inj (run.symm.trans (ready.thrown p.method abrupt))
    refine ⟨id,rfl,precise,?_⟩
    rw [precise,result] at done
    obtain ⟨_,_,done⟩ := unpack done
    exact (Option.some.inj done).symm

theorem Pass.calls {strict src} (accepted : Pass strict src) :
    ∃ ts p r h, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ Successful p r ∧
      Test262.Enumerate.Ran Test262.Enumerate.initial p.setup h ∧ Ready p h r.call ∧
      Objects.Enumerate.Trapped r.call.hooks r.call.start r.call.start r.call.slots.proxy
        r.call.slots.target r.call.slots.handler r.call.slots.fn ∧
      Objects.Enumerate.Enumerates r.call.ops r.call.start p.method
        (.object r.call.slots.proxy) r.trace ∧
      finish r.call r.trace p.expected = some r.finalState := by
  obtain ⟨ts,p,lex,read,r,ok⟩ := accepted
  obtain ⟨h,setup,ready,ran,done⟩ := ok
  exact ⟨ts,p,r,h,lex,read,⟨h,setup,ready,ran,done⟩,setup,ready,ready.trapped,ran,done⟩
end JsProof.Test262.EnumerateProxy
