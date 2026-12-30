import ObjectProxyMutation

/-!
The active trap must justify its success against the target as it exists
after the trap. Claims about new nonconfigurable fields cannot silently
succeed on an absent key, even on an extensible target.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Proxies.Forward
open Values

variable {S : Type}

namespace Mutations
open Properties (Fields)

def Defined (api : API S) (fuel : Nat) (k : Key) (d : Fields)
    (h : Heap S) (i : ObjectId) (out : Outcome S Bool) :=
  Dispatched api.links (api.select .define) (fun u j => api.direct u j k d)
    (defineTrap api k d) fuel h i out

def Reported (api : API S) (fuel : Nat) (k : Key) (h : Heap S)
    (i : ObjectId) (out : Outcome S (Option Descriptor)) :=
  Dispatched api.links (api.select .own) (fun u j => Integrity.ordinary.own u j k)
    (ownTrap api k) fuel h i out

variable {api : API S} {h t u : Heap S} {i target owner f : ObjectId}
  {k : Key} {n : Nat} {d : Fields} {out : Outcome S Bool} {o : Object}

theorem defined_iff : define api n k d h i = some out ↔ Defined api n k d h i out :=
  through_iff

theorem reported_iff {result} :
    own api n k h i = some result ↔ Reported api n k h i result := through_iff

theorem positive (live : api.links h i = .live target owner)
    (picked : api.select .define h owner = some (.normal (some f),t))
    (plain : api.links t target = .ordinary)
    (edited : api.edit t f owner target k d = some (.normal true,u))
    (site : u.node target = some o) :
    define api (n+1) k d h i =
      checked (Integrity.Proxy.honorsDefine o k d) u true := by
  rw [define,only_trap live picked,defineTrap]
  have yes : (guard (api.links t target = .ordinary) : Option Unit) = some () := by
    unfold guard
    rw [ite_eq_left plain]
    rfl
  rw [yes]
  change (api.edit t f owner target k d).bind (Integrity.Proxy.finishDefine target k d) = _
  rw [edited]
  change (u.node target).bind (fun obj => checked (Integrity.Proxy.honorsDefine obj k d) u true) = _
  rw [site];rfl

theorem cannot_fake_lock (live : api.links h i = .live target owner)
    (picked : api.select .define h owner = some (.normal (some f),t))
    (plain : api.links t target = .ordinary)
    (edited : api.edit t f owner target k d = some (.normal true,u))
    (site : u.node target = some o) (absent : o.own k = none)
    (lock : d.configurable = some false) :
    define api (n+1) k d h i = some (.typeError,u) := by
  rw [positive live picked plain edited site,Integrity.Proxy.honorsDefine,absent,lock]
  cases d.valid <;> cases o.extensible <;> rfl

theorem post_report {value : Option Descriptor}
    (live : api.links h i = .live target owner)
    (picked : api.select .own h owner = some (.normal (some f),t))
    (plain : api.links t target = .ordinary)
    (reported : api.report t f owner target k = some (.normal value,u))
    (site : u.node target = some o) :
    own api (n+1) k h i = checked (honorsOwn o k value) u value := by
  rw [own,only_trap live picked,ownTrap]
  have yes : (guard (api.links t target = .ordinary) : Option Unit) = some () := by
    unfold guard
    rw [ite_eq_left plain]
    rfl
  rw [yes]
  change (api.report t f owner target k).bind (fun r => validate target r (fun obj val => honorsOwn obj k val)) = _
  rw [reported]
  change (u.node target).bind (fun obj => checked (honorsOwn obj k value) u value) = _
  rw [site];rfl

end Mutations

end JsProof.Objects.Proxies.Forward
