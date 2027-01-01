import FlowClassProxyLinkBody

/-! Compose actions with events. A throw suppresses the continuation.
    A normal result passes the exact successor world and places
    earlier events before the continuation's observations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ProxyPrototype.LinkFlow
open Objects
open GeneratorMeta (V Store key str flag num)
open ProxyCall (Env bind change dataObject arrayObject)
open Flow.Linear (sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

def next (p : Work) (k : V → Work) : Work :=
  p.bind fun
  | (.abrupt e,log) => .done (.abrupt e,log)
  | (.normal v,log) =>
    (k v).bind fun r => .done (r.1,log ++ r.2)

variable {p : Work} {s : World} {out : Option Action}

theorem Same.then_do {k : V → Work} {f : V → World → Option Action}
    (head : Same p s out) (tail : ∀ v t, Same (k v) t (f v t)) :
    Same (next p k) s (do proceed (← out) f) := by
  unfold Same at head tail ⊢
  rw [next,sequence,head]
  cases out with
  | none => rfl
  | some a =>
    rcases a with ⟨reply,log,t⟩
    cases reply with
    | abrupt => rfl
    | normal v =>
      dsimp only [pack,Option.map_some,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,tail]
      dsimp only [proceed]
      cases f v t <;> rfl

theorem Same.from_query {A : Type} {k : A → Work} {op : Code A} {a : Option A}
    {f : A → Option Action} (head : Reads s op a) (tail : ∀ v, Same (k v) s (f v)) :
    Same (op.bind k) s (a >>= f) := by
  unfold Same at *
  unfold Reads at head
  rw [sequence,head]
  cases a with
  | none => rfl
  | some v => exact tail v

theorem Same.from_value {A : Type} {k : A → Work} {op : Code A} {a : Option (A × World)}
    {f : A × World → Option Action} (head : Flow.Linear.effect op s = a)
    (tail : ∀ v t, Same (k v) t (f (v,t))) :
    Same (op.bind k) s (a >>= f) := by
  unfold Same at *
  rw [sequence,head]
  cases a with
  | none => rfl
  | some r => cases r; exact tail _ _

theorem Same.fetch {A : Type} {k : A → Work} {a : Option A} {f : A → Option Action}
    (tail : ∀ v, Same (k v) s (f v)) :
    Same (Flow.Linear.fetch a k) s (a >>= f) := by
  cases a with
  | none => rfl
  | some v => exact tail v

theorem Same.trace {response events t} (exact : Same p s out) :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start p s)
      (Flow.VM.start (.done (response,events)) t) ↔ out = some (response,events,t) := by
  unfold Same at exact
  rw [Flow.Linear.trace_iff,exact]
  cases out with
  | none => exact ⟨(fun no => nomatch no),(fun no => nomatch no)⟩
  | some r =>
    rcases r with ⟨_,_,_⟩
    constructor <;> intro eq <;> cases eq <;> rfl

def direct (i : ObjectId) : Query → Work
  | .get => (ordinary i).bind fun o => .done (.normal (fromProto o.prototype),[])
  | .set parent => (update i parent).bind fun b => .done (.normal (flag b),[])
  | .extensible => (ordinary i).bind fun o => .done (.normal (flag o.extensible),[])
  | .prevent => (prevent i).bind fun _ => .done (.normal (flag true),[])

theorem direct_effect (i q s) : Same (direct i q) s (ProxyPrototype.direct s i q) := by
  cases q with
  | get | extensible =>
    rw [direct,ProxyPrototype.direct]
    apply Same.from_query (ordinary_effect i s)
    exact fun _ => rfl
  | set parent =>
    rw [direct,ProxyPrototype.direct]
    apply Same.from_value (updated i parent s)
    exact fun _ _ => rfl
  | prevent =>
    rw [Same,direct,sequence,prevented,ProxyPrototype.direct]
    cases close s i <;> rfl

end JsProof.Test262.ProxyPrototype.LinkFlow
