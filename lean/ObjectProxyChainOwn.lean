import ObjectProxyChain

/-! Add forwarding layers to the existing ownKeys and
getOwnPropertyDescriptor operations. When the target is ordinary,
delegate to the existing operation including trap validation. For a
proxy target, an absent outer trap forwards with the post-lookup heap.
An actual trap over an exotic target requires further invariants and
is not executed here. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Proxies.ChainOwn
open Values (Text)
variable {S A : Type}

def follow (api : Hooks S) (method : Method) (terminal : Direct S A) : Nat → Direct S A
  | 0,_,_ => none
  | n+1,h,i =>
    match api.link h i with
    | .ordinary => terminal h i
    | .revoked => some (.typeError,h)
    | .live t owner =>
      if api.link h t = .ordinary then terminal h i
      else (api.lookup h owner method).bind fun result next =>
        match result with
        | none => follow api method terminal n next t
        | some _ => none

variable {api : Hooks S} {method : Method} {terminal : Direct S A} {n : Nat}
  {h u : Heap S} {i t owner : ObjectId}

theorem ordinary (direct : api.link h i = .ordinary) :
    follow api method terminal (n+1) h i = terminal h i := by rw [follow,direct]

theorem revoked (dead : api.link h i = .revoked) :
    follow api method terminal (n+1) h i = some (.typeError,h) := by rw [follow,dead]

theorem single (live : api.link h i = .live t owner) (plain : api.link h t = .ordinary) :
    follow api method terminal (n+1) h i = terminal h i := by
  rw [follow,live]
  exact ite_eq_left plain

theorem forwarded (live : api.link h i = .live t owner) (nested : api.link h t ≠ .ordinary)
    (missing : api.lookup h owner method = (.normal none,u)) :
    follow api method terminal (n+1) h i = follow api method terminal n u t := by
  rw [follow,live]
  dsimp only
  rw [ite_eq_right nested,missing]
  rfl

theorem thrown (live : api.link h i = .live t owner) (nested : api.link h t ≠ .ordinary)
    (fail : api.lookup h owner method = (.throwValue err,u)) :
    follow api method terminal (n+1) h i = some (.throwValue err,u) := by
  rw [follow,live]
  dsimp only
  rw [ite_eq_right nested,fail]
  rfl

theorem typeError (live : api.link h i = .live t owner) (nested : api.link h t ≠ .ordinary)
    (fail : api.lookup h owner method = (.typeError,u)) :
    follow api method terminal (n+1) h i = some (.typeError,u) := by
  rw [follow,live]
  dsimp only
  rw [ite_eq_right nested,fail]
  rfl

def keys (api : Hooks S) := follow api .keys (Proxies.keys api)
def own (api : Hooks S) (k : Key) := follow api .own (fun h i => Proxies.own api h i k)

def visible (api : Hooks S) (depth : Nat) (i : ObjectId) :
    List Key → Heap S → Option (Outcome S (List Text))
  | [],s => some (.normal [],s)
  | .symbol _ :: tail,s => visible api depth i tail s
  | .string name :: tail,s =>
    (own api (.string name) depth s i).bind fun result =>
      result.bind fun d u =>
        (visible api depth i tail u).bind fun more =>
          more.bind fun names t =>
            some (.normal (if d.any Descriptor.enumerable then name :: names else names),t)

def names (api : Hooks S) (depth : Nat) : Direct S (List Text) := fun s i =>
  (keys api depth s i).bind fun result => result.bind (visible api depth i)

theorem firstFailure (bad : keys api n h i = some (.typeError,u)) :
    names api n h i = some (.typeError,u) := by rw [names,bad]; rfl

theorem hiddenHead (skip : own api (.string name) n h i = some (.normal none,u)) :
    visible api n i (.string name :: rest) h = visible api n i rest u := by
  rw [visible,skip]
  dsimp only [Option.bind,Outcome.bind]
  cases visible api n i rest u with
  | none => rfl
  | some result => cases result with
    | mk a s => cases a <;> rfl

end JsProof.Objects.Proxies.ChainOwn
