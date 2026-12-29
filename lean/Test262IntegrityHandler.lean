import ObjectIntegrityMutation

/-! Projection for one ordinary target, one handler containing a
single own data function and one live Proxy. Inherited Object
properties do not include any of the eight trap names below. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IntegrityHandler
open Objects
open Proxies (Method)

def root := 0
def target := 1
def handler := 2
def trap := 3
def proxy := 4

def key : Method → Key
  | .keys => .string ((bytes "ownKeys").map Char.toNat)
  | .own => Reflection.Trap.event .own
  | .read => Reflection.Trap.event .read
  | .write => Reflection.Trap.event .write
  | .define => Reflection.Trap.event .define
  | .setPrototype => .string ((bytes "setPrototypeOf").map Char.toNat)
  | .preventExtensions => Reflection.Trap.event .prevent
  | .isExtensible => Reflection.Trap.event .extensible

def plain : Object := {prototype := some root}

def holder (m : Method) : Object :=
  {plain with properties := [(key m,.fresh (.object trap))]}

def nodes (m : Method) (o : Object) : List Object :=
  [{},o,holder m,{},{}]

variable {S : Type}

def route (_ : Heap S) (i : ObjectId) : Proxies.Link :=
  if i == proxy then .live target handler else .ordinary

def select (h : Heap S) (i : ObjectId) (m : Method) : Outcome S (Option ObjectId) :=
  match Objects.get (fun _ _ _ h => (.typeError,h)) h i (key m) (.object i) 2 with
  | some (.normal .undef,t) => (.normal none,t)
  | some (.normal (.object fn),t) =>
    if fn == trap then (.normal (some fn),t) else (.typeError,t)
  | some (.throwValue e,t) => (.throwValue e,t)
  | some (_,t) => (.typeError,t)
  | none => (.typeError,h)

def base : Proxies.Hooks S := {Proxies.inert with link := route, lookup := select}

def receives (fn thisArg arg : ObjectId) :=
  decide (fn = trap ∧ thisArg = handler ∧ arg = target)

theorem receives_iff {fn receiver arg} : receives fn receiver arg = true ↔
    fn = trap ∧ receiver = handler ∧ arg = target :=
  decide_eq_true_iff

theorem routing (h : Heap S) :
    base.link h proxy = .live target handler ∧ base.link h target = .ordinary :=
  ⟨rfl,rfl⟩

theorem selected (m requested : Method) (o : Object) (tail : List Object) (s : S) :
    let h : Heap S := ⟨nodes m o ++ tail,s⟩
    base.lookup h handler requested =
      (.normal (if requested = m then some trap else none),h) := by
  cases m <;> cases requested <;> rfl

end JsProof.Test262.IntegrityHandler
