import Test262IntlReceiverCallsRealm

/-!
Test the public signature and the actual prototype chain. The
fallback method rejects even with arbitrary fallback symbol identity
or an effectful lookup handler. The getter case fails at [[Get]].
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlReceiverCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntlBrand (r initial live)
open Intl.Entry (Denies)

def missing (h : Store) : V → Bool
  | .object i => decide (Lineage.contains h i r.holder = some false)
  | _ => true

def rejects (a : API) (x : V) : Bool :=
  !(Intl.initialized (slots a) a.service.name x) &&
    match a.step with
    | .optional _ => missing (scene a) x
    | .direct _ => true

def Denied (a : API) (x : V) : Prop :=
  ∀ (id : SymbolId) (call : Calls Unit),
    Denies a.step (ops id call) (slots a) x a.args (scene a)

variable {a : API} {x : V}

theorem prototype (f : API) :
    ordinary.prototype (scene f) r.ctor = some (.normal (.object r.holder),scene f) := by
  cases f <;> kernel_rfl

theorem misses (ok : missing (scene a) x = true) :
    HasInstance.ResultOf ordinary (scene a) (.object r.ctor) x (.normal false,scene a) := by
  apply HasInstance.run_iff.mp
  cases x with
  | primitive | symbol => rfl
  | object i =>
    have miss : Lineage.contains (scene a) i r.holder = some false := of_decide_eq_true ok
    change (ordinary.prototype (scene a) r.ctor).bind (HasInstance.next ordinary i) = _
    rw [prototype]
    change HasInstance.ordinaryWalk (scene a) i r.holder = _
    rw [HasInstance.ordinaryWalk,miss]; rfl

theorem denied (ok : rejects a x = true) : Denied a x := by
  rw [rejects,Bool.and_eq_true,Bool.not_eq_true'] at ok
  intro id call
  obtain ⟨no,test⟩ := ok
  unfold API.service at no
  cases step : a.step with
  | direct service =>
    rw [step] at no
    exact Intl.Entry.immediate no
  | optional f =>
    rw [step] at no test
    exact Intl.Entry.optional no (misses test)

def RangeSafe (a : API) (x : V) : Prop :=
  ∀ m : Intl.Endpoints.Method, a.step = .direct m.service → a.name = m.name →
  ∀ (conv : Strings.Ops Unit) (p : ObjectId),
    Intl.Endpoints.run m (slots a) conv p (scene a) x a.args = some (.typeError,scene a)

theorem range (d : Denied a x) : RangeSafe a x := by
  intro m eq _ conv p
  have denied0 := d 0 ignoreCalls
  rw [eq] at denied0
  exact Intl.Entry.no_endpoints denied0 conv p

/-- Accessor invocation receives no arguments. Failure reading this
property prevents application of the would-be bound function. -/
theorem own (f : API) :
    (scene f).node r.holder = some (IntlBrand.plain.put (key f.name) (f.site.field r.function)) := by
  cases f <;> rfl

theorem read_first (getter : a.getter = true) (call : Calls Unit)
    (fault : call r.function (.object r.holder) [] (scene a) = (.typeError,scene a)) :
    Objects.get call (scene a) r.holder (key a.name) (.object r.holder) 1 =
      some (.typeError,scene a) := by
  have g : a.site.getter = true := getter
  have eq : a.site.field r.function = TemporalGetter.field r.function := by
    rw [IntlBrand.Site.field,ite_eq_left g]
  have hit := Search.own (n:=0) (own a) (Object.own_put _ _ _)
  rw [Objects.get,search_iff.mp hit,eq]
  exact congrArg some fault
end JsProof.Test262.IntlReceiverCalls
