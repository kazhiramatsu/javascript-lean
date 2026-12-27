import Test262ClassPrivateEval

/-!
The two runtime TypeError derivations are disjoint. When the public
method is present the failed slot is owned by the first class even if
the second class declares a private member of the same spelling. The
early-error probes do not reach any runtime lookup or marker write.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateEval
open Values Objects

theorem declares_self (label : String) :
    PrivateScope.declares (scope (some label)).entries label = true := by
  change ((true && (label == label)) || false) = true
  change ((true && decide (label = label)) || false) = true
  rw [decide_eq_true rfl]
  rfl

theorem in_class (c : Code) (flag : Bool) :
    c.instantiate [scope (some c.label)] flag = .execute (c.marker.isSome || flag) := by
  have valid : c.valid [scope (some c.label)] = true :=
    Code.resolves.mpr ⟨_,.here (declares_self c.label)⟩
  rw [Code.instantiate,valid]
  rfl

theorem Early.Passed.before_write {e : Early} {events} (ok : e.Passed events) (flag : Bool) :
    e.code.instantiate e.host.env flag = .rejected flag :=
  Code.rejects_iff.mpr ⟨ok.1,rfl⟩

theorem Early.Passed.not_declared {e : Early} {events} (ok : e.Passed events) :
    e.host.env ≠ [scope (some e.code.label)] := by
  intro same
  have no := ok.before_write false
  rw [same,in_class] at no
  cases no

theorem Method.Passed.brand {m : Method} {events}
    (ok : m.Passed events) (same : m.called = m.name) :
    events = [.same m.expect m.expect,.caught .brand] ∧
      ∃ p next id after f r, m.Prepared p ∧ m.Positive p next ∧
        Receiver m.other.isStatic p.second next id after ∧
        m.Selected p after m.called f ∧
        (m.activation f id []).eval after = some (.typeError,after) ∧
        Fresh.Prepared (m.code.access m.returns) f.ctx id (arguments m.params []) r ∧
        r.address.receiver = id ∧ r.address.owner = p.first.cls.ctor ∧
        r.address.owner ≠ p.second.cls.ctor ∧ findSlot after.heap r.address = none := by
  obtain ⟨p,next,id,after,_,pair,read,new,kind,order⟩ := ok
  cases kind with
  | undefinedCall diff _ => exact False.elim (diff same)
  | @brand f _ chosen absence =>
    obtain ⟨_,ran,r,ready,target,lexical,slot⟩ := absence
    have ctx : f.ctx.owner = p.first.cls.ctor := by
      obtain ⟨_,_,_,_,owner⟩ := chosen
      exact owner
    have first : r.address.owner = p.first.cls.ctor := lexical.trans ctx
    have other : r.address.owner ≠ p.second.cls.ctor := by
      obtain ⟨_,_,_,_,lt,_,_⟩ := pair
      rw [first]
      exact Nat.ne_of_lt lt
    exact ⟨order,p,next,id,after,f,r,pair,read,new,chosen,ran,ready,target,first,other,slot⟩

theorem Method.Passed.cause {m : Method} {events} (ok : m.Passed events) :
    events = [.same m.expect m.expect,
      .caught (if m.called = m.name then .brand else .undefinedCall)] := by
  split
  · rename_i present
    exact (ok.brand present).1
  · rename_i absent
    exact (ok.misspelled absent).1

theorem Initializer.Passed.after_setter {f : Initializer} {events key}
    (ok : f.Passed events) (comma : f.thenRead = some key) :
    ∃ info initial id ready value next h,
      Fresh.Created initial info id ready ∧
      Fresh.getValue next id key = some (.primitive value) ∧
      define next.heap id f.field (.fresh (.primitive value)) = some h ∧
      Fresh.getValue {next with heap := h} id f.field = some (.primitive f.expect) := by
  obtain ⟨info,initial,id,ready,value,next,h,_,_,create,check,defined,read,_⟩ := ok
  rw [comma] at check
  exact ⟨info,initial,id,ready,value,next,h,create,check.field,defined,read⟩
end JsProof.Test262.Classes.PrivateEval
