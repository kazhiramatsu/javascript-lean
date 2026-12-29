import Test262JSONStringProxyHooks

/-! Different failure points. An IsArray error when preparing a
replacer happens before creating the holder, even for a primitive
root. A revoked object used as a value fails during Get(toJSON)
after the enclosing property read and before applying a replacer. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONStringProxy
open Objects
open Values (Text)
open GeneratorMeta (V)
open JSONStringRealm (State Facts localValue)
open JSONStringValue (Term evaluate)
open JSONStringify (Args Reply)
open Reviver (Through)
open Objects.Assign (bind_some_iff)

theorem revoked_replacer {slots i} (h : State)
    (dead : link slots i = .revoked) (notFunction : JSONStringRealm.callable h i = false)
    (n proto v space) :
    JSONSetup.Run (ops slots h) n proto h v (.object i) space (.typeError,h) := by
  refine Through.error (Through.error ?_)
  rw [JSONSetup.Choose]
  change (ops slots h).writer.callable i = false at notFunction
  rw [notFunction]
  exact Through.error (revoked_brand dead h h)

theorem revoked_value {slots i} {h t source : State}
    (dead : link slots i = .revoked)
    (read : getV slots h (.object holder) name = some (.normal (.object i),t))
    (n frame) :
    JSONWrite.Trace (ops slots source).writer (n+1) frame h holder name (.typeError,t) := by
  rw [JSONWrite.Trace,JSONWrite.Prepare]
  exact Through.error (Through.normal read (Through.error (Through.error (revoked_get dead t))))

structure World where
  heap : State
  slots : Table

def initial : World := ⟨JSONStringRealm.initial,[]⟩

def install (slots : Table) (h : State) (name : String) (target : ObjectId)
    (style : Style) (form : Form) : World :=
  let (slot,t) := create h target style form
  let bindings := (name,Value.object slot.proxy)::t.extra.locals
  ⟨{t with extra := {t.extra with locals := bindings}},slot::slots⟩

theorem first_link (slot : Slot) (slots : Table) : link (slot::slots) slot.proxy = slot.link := by
  rw [link,findProxy,List.find?_cons,decide_eq_true (Eq.refl _)]

theorem installed_revoke (slots h x target style foreign) :
    let s := install slots h x target style (.revoked foreign)
    let proxy := (create h target style (.revoked foreign)).1.proxy
    (∃ tail, s.heap.extra.locals = (x,.object proxy)::tail) ∧ link s.slots proxy = .revoked := by
  dsimp only [install]
  exact ⟨⟨_,rfl⟩,(first_link ..).trans (created_revoked ..)⟩

def declare (s : World) (name : String) (arg : Term) (style : Style) (form : Form) :
    Option World := do
  guard ((localValue s.heap name).isNone)
  let (.object target,h) ← evaluate s.heap arg | none
  return install s.slots h name target style form

def Declaration (s : World) (name : String) (arg : Term) (style : Style) (form : Form)
    (u : World) : Prop :=
  localValue s.heap name = none ∧ ∃ target h, evaluate s.heap arg = some (.object target,h) ∧
    u = install s.slots h name target style form

theorem declared {s name arg style form u}
    (ok : declare s name arg style form = some u) : Declaration s name arg style form u := by
  unfold declare at ok
  obtain ⟨_,free,ok⟩ := bind_some_iff.mp ok
  have free := ModuleJSON.acceptedGuard free
  obtain ⟨⟨v,h⟩,read,ok⟩ := bind_some_iff.mp ok
  refine ⟨?_,?_⟩
  · cases found : localValue s.heap name with
    | none => rfl
    | some v => rw [found] at free; cases free
  · cases v with
    | primitive | symbol => cases ok
    | object i => exact ⟨i,h,read,(Option.some.inj ok).symm⟩

def call (s : World) (a : Args) : Option Reply := do
  let (v,t) ← evaluate s.heap a.value
  let (r,u) ← evaluate t a.replacer
  let (space,h) ← evaluate u a.space
  JSONSetup.run (ops s.slots h) 64 0 h v r space

def Called (s : World) (a : Args) (out : Reply) :=
  ∃ v t r u gap h,
    evaluate s.heap a.value = some (v,t) ∧ evaluate t a.replacer = some (r,u) ∧
    evaluate u a.space = some (gap,h) ∧ JSONSetup.Run (ops s.slots h) 64 0 h v r gap out

theorem called {s a out} (ok : call s a = some out) : Called s a out := by
  unfold call at ok
  obtain ⟨⟨v,t⟩,value,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨r,u⟩,replacer,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨gap,h⟩,space,ok⟩ := bind_some_iff.mp ok
  exact ⟨v,t,r,u,gap,h,value,replacer,space,JSONSetup.run_iff.mp ok⟩

end JsProof.Test262.JSONStringProxy
