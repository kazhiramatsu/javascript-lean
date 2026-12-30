import Test262IntlReceiverCallsGuard

/-!
Check the prototype field, descriptor capture or raw property get,
and Function.prototype.call where used. Direct calls to extracted
built-ins do not convert undefined into the global object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlReceiverCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntlBrand (r initial live ready)
open IntrinsicOwn (Reads)

def appears (a : API) :=
  a.site.appears && (match a.step with
    | .direct _ => a.site.admitted
    | .optional _ => true)

def Published (a : API) : Prop :=
  (if a.getter then a.name ∈ IntlAPI.getters a.service.name
   else ∃ m, m ∈ IntlAPI.methods a.service.name ∧
    m.owner = ["Intl",a.service.name,"prototype"] ∧ m.key = a.name) ∧
  (∀ s, a.step = .direct s → a.site.Listed)

theorem published {a : API} (ok : appears a = true) : Published a := by
  rw [appears,Bool.and_eq_true,IntlBrand.Site.appears] at ok
  refine ⟨?_, fun service eq => ?_⟩
  · have first := ok.1
    change (if a.site.getter then a.name ∈ IntlAPI.getters a.service.name else _)
    cases v : a.site.getter with
    | true => rw [v] at first; exact TemporalGetter.member first
    | false => rw [v] at first; exact TemporalBuiltin.selected first
  · have given := ok.2
    rw [eq] at given
    exact IntlBrand.listed given

def captured (a : API) := appears a && IntlBrand.loads a.site (scene a)

structure Captured (a : API) : Prop where
  member : Published a
  found : ∀ strict, IntlBrand.Resolved strict r a.site (initial a.site) (ready a.site)
  loaded : IntlBrand.Loaded a.site (scene a)

theorem capture {a : API} (ok : captured a = true) : Captured a := by
  rw [captured,Bool.and_eq_true] at ok
  exact ⟨published ok.1,fun strict => IntlBrand.resolves strict (live _),IntlBrand.loaded ok.2⟩

def checked (a : API) (t : Attempt) : Bool :=
  (match t.access with
   | .viaCall => true
   | .local => decide (t.receiver = .undef)
   | .property => decide (t.receiver = .proto)) &&
  rejects a t.receiver.value

structure Attempted (a : API) (t : Attempt) : Prop where
  localCall : t.access = .local → t.receiver.value = .undef
  property : t.access = .property → t.receiver.value = .object r.holder
  throws : Denied a t.receiver.value
  noArgumentsConverted : RangeSafe a t.receiver.value

theorem attempt {a : API} {t : Attempt} (ok : checked a t = true) : Attempted a t := by
  rw [checked,Bool.and_eq_true] at ok
  have no := denied ok.2
  refine ⟨?_,?_,no,range no⟩
  · intro eq; have check := ok.1; rw [eq] at check
    have v : t.receiver = .undef := of_decide_eq_true check
    rw [v]; rfl
  · intro eq; have check := ok.1; rw [eq] at check
    have v : t.receiver = .proto := of_decide_eq_true check
    rw [v]; rfl

def accessor (a : API) :=
  appears a && a.getter && rejects a (.object r.holder)

def dispatch (a : API) (id : SymbolId) (call : Calls Unit) (enabled : Bool)
    (k : Intl.Entry.After Unit V) : Calls Unit := fun i x args h =>
  if i = r.function then
    (Intl.Entry.invoke a.step (ops id call) enabled (slots a) x args h k).getD (.normal .undef,h)
  else call i x args h

theorem get_before {a : API} (getter : a.getter = true)
    (d : Denied a (.object r.holder)) (id : SymbolId) (call : Calls Unit)
    (enabled : Bool) (k : Intl.Entry.After Unit V) :
    Objects.get (dispatch a id call enabled k) (scene a) r.holder (key a.name)
      (.object r.holder) 1 = some (.typeError,scene a) := by
  apply read_first getter
  have noArgs : a.args = [] := by
    cases a <;> first | rfl | cases getter
  have fail := d id call enabled V k
  rw [noArgs] at fail
  rw [dispatch,ite_eq_left rfl,fail];rfl

structure AbruptGet (a : API) : Prop where
  field : Published a
  own : IntlBrand.Live r a.site (initial a.site)
  getter : a.getter = true
  failed : Denied a (.object r.holder)
  get : ∀ id call enabled k,
    Objects.get (dispatch a id call enabled k) (scene a) r.holder (key a.name)
      (.object r.holder) 1 = some (.typeError,scene a)

theorem failure {a : API} (ok : accessor a = true) : AbruptGet a := by
  rw [accessor,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨published ok.1.1,live _,ok.1.2,denied ok.2,get_before ok.1.2 (denied ok.2)⟩

end JsProof.Test262.IntlReceiverCalls
