import ObjectLegacyAccessorOrdinary
import ObjectProxyDispatch

/-!
Proxy dispatch for lookup and definition. Own-property reports use the
ordinary proxy invariant machinery. A present custom getPrototypeOf or
defineProperty trap is supported only on abrupt completion. A normal
return requires additional invariants and is explicitly unsupported.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Legacy
open Properties

variable {S A : Type}

structure Traps (S : Type) where
  base : Proxies.Hooks S
  chooseParent : Heap S → ObjectId → Outcome S (Option ObjectId)
  parent : Heap S → ObjectId → ObjectId → ObjectId → Option (Outcome S Value)
  define : Heap S → ObjectId → ObjectId → ObjectId → Key → Fields → Option (Outcome S Value)

def abrupt : Outcome S Value → Option (Outcome S A)
  | (.normal _,_) => none
  | (.typeError,h) => some (.typeError,h)
  | (.throwValue v,h) => some (.throwValue v,h)

def Traps.readParent (p : Traps S) (h : Heap S) (i : ObjectId) :
    Option (Outcome S (Option ObjectId)) :=
  match p.base.link h i with
  | .ordinary => ordinaryParent h i
  | .revoked => some (.typeError,h)
  | .live target handler =>
    match p.base.link h target with
    | .ordinary =>
      (p.chooseParent h handler).bind fun selected t =>
        match selected with
        | none => ordinaryParent t target
        | some trap => (p.parent t trap handler target).bind abrupt
    | _ => none

def Traps.install (p : Traps S) (h : Heap S) (i : ObjectId) (k : Key) (d : Fields) :
    Option (Outcome S Unit) :=
  Proxies.dispatch p.base .define (fun t j => ordinaryDefine t j k d)
    (fun t fn owner target => (p.define t fn owner target k d).bind abrupt) h i

def proxies (p : Traps S) (r : Boxing.Realm S) (callable : Heap S → ObjectId → Bool)
    (convert : Heap S → Value → Option (Outcome S Key)) : Operations S :=
  ⟨r,callable,convert,Proxies.own p.base,p.readParent,p.install⟩

variable {p : Traps S} {h t u : Heap S} {i target owner fn : Nat}
  {k : Key} {d : Fields} {v : Value}

theorem own_forward (live : p.base.link h i = .live target owner)
    (plain : p.base.link h target = .ordinary)
    (noneSelected : p.base.lookup h owner .own = (.normal none,t)) :
    Proxies.own p.base h i k = ordinaryOwn t target k := by
  rw [Proxies.own,Proxies.forwarded live plain noneSelected]
  rfl

theorem own_throw (live : p.base.link h i = .live target owner)
    (plain : p.base.link h target = .ordinary)
    (chosen : p.base.lookup h owner .own = (.normal (some fn),t))
    (bad : p.base.own t fn owner target k = (.throwValue v,u)) :
    Proxies.own p.base h i k = some (.throwValue v,u) := by
  rw [Proxies.own,Proxies.trapped_after_lookup live plain chosen]
  rw [bad] <;> rfl

theorem parent_forward (live : p.base.link h i = .live target owner)
    (plain : p.base.link h target = .ordinary)
    (noneSelected : p.chooseParent h owner = (.normal none,t)) :
    p.readParent h i = ordinaryParent t target := by
  rw [Traps.readParent,live]
  dsimp only
  rw [plain]
  dsimp only
  rw [noneSelected]; rfl

theorem parent_throw (live : p.base.link h i = .live target owner)
    (plain : p.base.link h target = .ordinary)
    (chosen : p.chooseParent h owner = (.normal (some fn),t))
    (bad : p.parent t fn owner target = some (.throwValue v,u)) :
    p.readParent h i = some (.throwValue v,u) := by
  rw [Traps.readParent,live]
  dsimp only
  rw [plain]
  dsimp only
  rw [chosen]
  dsimp only [Outcome.bind]
  rw [bad]; rfl

theorem define_forward (live : p.base.link h i = .live target owner)
    (plain : p.base.link h target = .ordinary)
    (noneSelected : p.base.lookup h owner .define = (.normal none,t)) :
    p.install h i k d = ordinaryDefine t target k d := by
  rw [Traps.install,Proxies.forwarded live plain noneSelected]

theorem define_throw (live : p.base.link h i = .live target owner)
    (plain : p.base.link h target = .ordinary)
    (chosen : p.base.lookup h owner .define = (.normal (some fn),t))
    (bad : p.define t fn owner target k d = some (.throwValue v,u)) :
    p.install h i k d = some (.throwValue v,u) := by
  rw [Traps.install,Proxies.trapped_after_lookup live plain chosen]
  rw [bad] <;> rfl

end JsProof.Objects.Legacy
