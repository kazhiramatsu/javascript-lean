import ObjectProxyChecks
import ObjectAccess

/-! A revocable proxy over an ordinary target. The handler lookup,
individual call and optional descriptor conversion are explicit,
effectful operations. A fresh lookup is made for every internal method.
The snapshot of the target and handler is retained across that lookup.
An unsupported nested proxy returns none. Proxy targets and their
prototype chains must consist of valid ordinary objects. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Proxies
variable {S A B : Type}

inductive Link where
  | ordinary
  | revoked
  | live (target handler : ObjectId)
  deriving Repr, DecidableEq

inductive Method where
  | keys | own | read | write | define | setPrototype | preventExtensions | isExtensible
  deriving Repr, DecidableEq

inductive Report where
  | invalid
  | missing
  | full (descriptor : Descriptor)
  | delayed (object : ObjectId)
  deriving Repr, DecidableEq

-- Callback identities are in argument order trap, handler, target.
-- A keys callback includes CreateListFromArrayLike, producing only
-- property keys or an exception. A write callback includes ToBoolean.
structure Hooks (S : Type) where
  link : Heap S → ObjectId → Link
  lookup : Heap S → ObjectId → Method → Outcome S (Option ObjectId)
  keys : Heap S → ObjectId → ObjectId → ObjectId → Outcome S (List Key)
  own : Heap S → ObjectId → ObjectId → ObjectId → Key → Outcome S Report
  complete : Heap S → ObjectId → Outcome S Descriptor
  read : Heap S → ObjectId → ObjectId → ObjectId → Key → Value → Outcome S Value
  write : Heap S → ObjectId → ObjectId → ObjectId → Key → Value → Value → Outcome S Bool
  setPrototype : Heap S → ObjectId → ObjectId → ObjectId → Option ObjectId → Outcome S Bool

-- No trap or handler defaults are trusted for a live proxy. These default
-- callbacks are inert for ordinary objects, and fail if unexpectedly used.
def inert : Hooks S where
  link := fun _ _ => .ordinary
  lookup := fun h _ _ => (.normal none,h)
  keys := fun h _ _ _ => (.typeError,h)
  own := fun h _ _ _ _ => (.typeError,h)
  complete := fun h _ => (.typeError,h)
  read := fun h _ _ _ _ _ => (.typeError,h)
  write := fun h _ _ _ _ _ _ => (.typeError,h)
  setPrototype := fun h _ _ _ _ => (.typeError,h)

abbrev Direct (S A : Type) := Heap S → ObjectId → Option (Outcome S A)
abbrev Trapped (S A : Type) :=
  Heap S → ObjectId → ObjectId → ObjectId → Option (Outcome S A)

def dispatch (hooks : Hooks S) (method : Method)
    (direct : Direct S A) (trapped : Trapped S A) (h : Heap S) (base : ObjectId) :
    Option (Outcome S A) :=
  match hooks.link h base with
  | .ordinary => direct h base
  | .revoked => some (.typeError,h)
  | .live target handler =>
    match hooks.link h target with
    | .ordinary =>
      (hooks.lookup h handler method).bind fun chosen next =>
        match chosen with
        | none => direct next target
        | some trap => trapped next trap handler target
    | _ => none

def checked (valid : Bool) (h : Heap S) (value : A) : Option (Outcome S A) :=
  if valid then some (.normal value,h) else some (.typeError,h)

def validate (target : ObjectId) (out : Outcome S A) (accept : Object → A → Bool) :
    Option (Outcome S A) :=
  out.bind fun value h => do
    let o ← h.node target
    checked (accept o value) h value

def keys (hooks : Hooks S) : Direct S (List Key) :=
  dispatch hooks .keys
    (fun h i => (h.node i).map (fun o => (.normal o.ownKeys,h)))
    (fun h f handler target => validate target (hooks.keys h f handler target) honorsKeys)

-- GetOwnProperty obtains the current target descriptor and extensibility
-- before ToPropertyDescriptor. Conversion may invoke getters and mutate
-- the target. Validation still uses the pre-conversion snapshot.
def finishReport (hooks : Hooks S) (k : Key) (snapshot : Object) (h : Heap S) :
    Report → Option (Outcome S (Option Descriptor))
  | .invalid => some (.typeError,h)
  | .missing => checked (honorsOwn snapshot k none) h none
  | .full d => checked (honorsOwn snapshot k (some d)) h (some d)
  | .delayed id => (hooks.complete h id).bind fun d after =>
      checked (honorsOwn snapshot k (some d)) after (some d)

def own (hooks : Hooks S) (h : Heap S) (i : ObjectId) (k : Key) :
    Option (Outcome S (Option Descriptor)) :=
  dispatch hooks .own
    (fun state id => (state.node id).map (fun o => (.normal (o.own k),state)))
    (fun state f handler target =>
      (hooks.own state f handler target k).bind fun report after => do
        let snapshot ← after.node target
        finishReport hooks k snapshot after report)
    h i

def get (hooks : Hooks S) (call : Calls S) (h : Heap S) (i : ObjectId) (k : Key)
    (receiver : Value) : Option (Outcome S Value) :=
  dispatch hooks .read
    (fun state base => Objects.get call state base k receiver state.nodes.length)
    (fun state f handler target =>
      validate target (hooks.read state f handler target k receiver)
        (fun o value => honorsRead value (o.own k))) h i

variable {hooks : Hooks S} {h h' after : Heap S} {i t handler f : ObjectId}
  {method : Method} {direct : Direct S A} {trapped : Trapped S A}

theorem revoked (dead : hooks.link h i = .revoked) :
    dispatch hooks method direct trapped h i = some (.typeError,h) := by
  rw [dispatch,dead]

theorem forwarded (proxy : hooks.link h i = .live t handler) (base : hooks.link h t = .ordinary)
    (absent : hooks.lookup h handler method = (.normal none,h')) :
    dispatch hooks method direct trapped h i = direct h' t := by
  rw [dispatch,proxy]
  simp only [base,absent,Outcome.bind]

theorem trapped_after_lookup (proxy : hooks.link h i = .live t handler)
    (base : hooks.link h t = .ordinary)
    (chosen : hooks.lookup h handler method = (.normal (some f),h')) :
    dispatch hooks method direct trapped h i = trapped h' f handler t := by
  rw [dispatch,proxy]
  simp only [base,chosen,Outcome.bind]

theorem lookup_thrown {error : Value} (proxy : hooks.link h i = .live t handler)
    (base : hooks.link h t = .ordinary)
    (bad : hooks.lookup h handler method = (.throwValue error,h')) :
    dispatch hooks method direct trapped h i = some (.throwValue error,h') := by
  rw [dispatch,proxy]
  simp only [base,bad,Outcome.bind]

theorem validate_normal {o : Object} (found : h.node t = some o) (v : A)
    (accept : Object → A → Bool) :
    validate t (.normal v,h) accept = checked (accept o v) h v := by
  simp only [validate,Outcome.bind,found]
  rfl

theorem delayed_report {id : ObjectId} {d : Descriptor}
    (converted : hooks.complete h id = (.normal d,after)) (key : Key) (snapshot : Object) :
    finishReport hooks key snapshot h (.delayed id) =
      checked (honorsOwn snapshot key (some d)) after (some d) := by
  rw [finishReport,converted]
  rfl

theorem keys_normal {xs : List Key} {o : Object}
    (proxy : hooks.link h i = .live t handler) (base : hooks.link h t = .ordinary)
    (chosen : hooks.lookup h handler .keys = (.normal (some f),h'))
    (result : hooks.keys h' f handler t = (.normal xs,after)) (node : after.node t = some o) :
    keys hooks h i = checked (honorsKeys o xs) after xs := by
  rw [keys,trapped_after_lookup proxy base chosen,result,validate_normal node]

theorem read_normal {v : Value} {receiver : Value} {o : Object} {k : Key}
    (proxy : hooks.link h i = .live t handler) (base : hooks.link h t = .ordinary)
    (chosen : hooks.lookup h handler .read = (.normal (some f),h'))
    (result : hooks.read h' f handler t k receiver = (.normal v,after))
    (node : after.node t = some o) (call : Calls S) :
    get hooks call h i k receiver = checked (honorsRead v (o.own k)) after v := by
  rw [get,trapped_after_lookup proxy base chosen,result,validate_normal node]

end JsProof.Objects.Proxies
