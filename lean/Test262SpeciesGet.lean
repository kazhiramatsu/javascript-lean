import Test262SpeciesHeap

/-! Proxy handlers in this fragment are empty. Revocation rejects even
the first length lookup. A successful transparent forwarding step keeps
the original receiver for each getter on the target's prototype chain. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesScripts
open Objects

def proxy (h : Realm) (target : ObjectId) : ObjectId × Realm :=
  let (id,t) := h.allocate {}
  let flags : Methods := ⟨callable h (.object target),(kind h target).constructible⟩
  (id,{t with extra := {t.extra with
    methods := (id,flags) :: t.extra.methods
    proxies := (id,some target) :: t.extra.proxies}})

theorem proxy_callable (h : Realm) (id : ObjectId) :
    callable (proxy h id).2 (.object (proxy h id).1) = callable h (.object id) := by
  rw [callable]
  dsimp only [proxy,Heap.allocate]
  rw [entry_hit]

theorem proxy_constructor (h : Realm) (id : ObjectId) :
    (kind (proxy h id).2 (proxy h id).1).constructible = (kind h id).constructible := by
  rw [kind]
  dsimp only [proxy,Heap.allocate]
  rw [entry_hit]
  dsimp only
  cases (kind h id).constructible <;> rfl

theorem nested_constructor (h : Realm) (id : ObjectId) :
    let inner := proxy h id
    let outer := proxy inner.2 inner.1
    (kind outer.2 outer.1).constructible = (kind h id).constructible := by
  dsimp only
  rw [proxy_constructor,proxy_constructor]

def revocable (h : Realm) (target : ObjectId) : V × Realm :=
  let (id,t) := proxy h target
  let (record,u) := t.allocate (plainObject.put proxyKey (.fresh (.object id)))
  (.object record,{u with extra := {u.extra with records := (record,id) :: u.extra.records}})

def revoke (h : Realm) (record : ObjectId) : Option Realm := do
  let id ← entry record h.extra.records
  return {h with extra := {h.extra with proxies := (id,none) :: h.extra.proxies}}

def target (h : Realm) (id : ObjectId) : Nat → Option (Option ObjectId)
  | 0 => none
  | n+1 =>
    match entry id h.extra.proxies with
    | none => some (some id)
    | some none => some none
    | some (some next) => target h next n

def resolve (h : Realm) (id : ObjectId) := target h id h.nodes.length

def isArray (h : Realm) (id : ObjectId) : Option (Outcome State Bool) := do
  match ← resolve h id with
  | none => return (.typeError,h)
  | some i =>
    guard (h.node i).isSome
    return (.normal (h.extra.arrays.contains i),h)

def increase (h : Realm) (name : String) (amount : Nat) : Option Realm := do
  let .primitive (.number x) ← lookup h name | none
  let n ← Arrays.asLength x
  guard (n + amount ≤ 9007199254740991)
  return put h name (index (n+amount))

def runBody (h : Realm) (receiver : V) (args : List V) : Body → Option (Outcome State V)
  | .empty => some (.normal .undef,h)
  | .pass => some (.normal (.primitive (.flag true)),h)
  | .identity => some (.normal (args.head?.getD .undef),h)
  | .signal => some (raises h .harness)
  | .add name amount => do return (.normal .undef,← increase h name amount)
  | .species => some (.normal receiver,h)
  | .block _ => none

def invokeDirect (h : Realm) (id : ObjectId) (receiver : V) (args : List V) : Option (Outcome State V) := do
  let code ← entry id h.extra.functions
  runBody (note h id receiver args) receiver args code

def invoke (h : Realm) (id : ObjectId) (receiver : V) (args : List V) : Option (Outcome State V) := do
  match ← resolve h id with
  | none => return (.typeError,h)
  | some base => invokeDirect h base receiver args

def read (h : Realm) (receiver : V) : Option Descriptor → Option (Outcome State V)
  | none | some (.accessor none ..) => some (.normal .undef,h)
  | some (.data v ..) => some (.normal v,h)
  | some (.accessor (some id) ..) => invoke h id receiver []

def get (h : Realm) (id : ObjectId) (k : Key) : Option (Outcome State V) := do
  match ← resolve h id with
  | none => return (.typeError,h)
  | some base =>
    let hit ← search h base k h.nodes.length
    read h (.object id) (hit.map Found.descriptor)

def has (h : Realm) (id : ObjectId) (k : Key) : Option (Outcome State Bool) := do
  match ← resolve h id with
  | none => return (.typeError,h)
  | some base =>
    let hit ← search h base k h.nodes.length
    return (.normal hit.isSome,h)

def calls : Calls State := fun id receiver args h => (invoke h id receiver args).getD (.typeError,h)

variable {h t : Realm} {id owner base : ObjectId} {k : Key} {out : Outcome State V}

theorem revoked (ok : revoke h owner = some t) :
    ∃ proxyId, entry owner h.extra.records = some proxyId ∧
      entry proxyId t.extra.proxies = some none ∧ t.nodes = h.nodes := by
  obtain ⟨_,present,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq
  exact ⟨_,present,entry_hit _ _ _,rfl⟩

theorem methods_preserved (ok : revoke h owner = some t) (i : ObjectId) :
    callable t (.object i) = callable h (.object i) ∧ kind t i = kind h i := by
  obtain ⟨_,_,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq
  exact ⟨rfl,rfl⟩

theorem forwarded_call (alive : resolve h id = some (some base)) (receiver : V) (args : List V) :
    invoke h id receiver args = invokeDirect h base receiver args := by
  rw [invoke,alive]
  rfl

theorem forwarding (alive : entry id h.extra.proxies = some (some base)) (n : Nat) :
    target h id (n+1) = target h base n := by rw [target,alive]

theorem dead (off : entry id h.extra.proxies = some none) (room : 0 < h.nodes.length) :
    resolve h id = some none := by
  rw [resolve]
  cases n : h.nodes.length with
  | zero => rw [n] at room; cases room
  | succ => rw [target,off]

theorem no_trap (off : resolve h id = some none) (k : Key) :
    get h id k = some (.typeError,h) ∧ isArray h id = some (.typeError,h) ∧
      has h id k = some (.typeError,h) := by
  rw [get,has,isArray,off]
  exact ⟨rfl,rfl,rfl⟩

theorem descriptor_result {d : Option Descriptor} {v : V} (ok : read h v d = some out) :
    readDescriptor calls h v d = out := by
  cases d with
  | none => cases ok; rfl
  | some d =>
    cases d with
    | data => cases ok; rfl
    | accessor getter =>
      cases getter with
      | none => cases ok; rfl
      | some i =>
        change invoke h i v [] = some out at ok
        change (invoke h i v []).getD _ = _
        rw [ok]
        rfl

theorem forwarded_get (alive : resolve h id = some (some base)) (ok : get h id k = some out) :
    Get calls h base k (.object id) h.nodes.length out := by
  rw [get,alive] at ok
  dsimp only [Bind.bind,Option.bind] at ok
  obtain ⟨_,found,seen⟩ := Assign.bind_some_iff.mp ok
  rw [get_iff,Objects.get,found]
  exact congrArg some (descriptor_result seen)

theorem forwarded_getter {g : ObjectId} {s : Option ObjectId} {en conf : Bool}
    (alive : resolve h id = some (some base))
    (found : search h base k h.nodes.length =
      some (some ⟨owner,.accessor (some g) s en conf⟩)) :
    get h id k = invoke h g (.object id) [] := by
  rw [get,alive]
  dsimp only [Bind.bind,Option.bind]
  rw [found]
  rfl

end JsProof.Test262.SpeciesScripts
