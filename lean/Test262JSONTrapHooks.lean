import Test262JSONTrapRealm

/-! Use the ordinary hook lookup image and the general proxy
dispatchers. The throwing define trap ignores its descriptor argument
and the delete trap ignores both arguments. Neither can observe a
descriptor object allocation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONTrap
open Objects
open GeneratorMeta (V key)

def method : Proxies.Method → Key
  | .read => key "get"
  | .keys => key "ownKeys"
  | .own => key "getOwnPropertyDescriptor"
  | .define => key "defineProperty"
  | .write => key "set"
  | .isExtensible => key "isExtensible"
  | .preventExtensions => key "preventExtensions"
  | .setPrototype => key "setPrototypeOf"

def exactCall (f owner target : ObjectId) :=
  decide (f = trapFn) && decide (owner = handlerId) && decide (target = targetId)

def readTrap (trap : Trap) (s : State) (fn owner target : ObjectId)
    (k : Key) (receiver : V) : Outcome Log V :=
  if exactCall fn owner target && decide (receiver = .object proxyId) then
    if k = Assign.lengthKey then
      if trap = .valueOf then (.normal (.object coercerId),s)
      else fault .length s
    else (.normal .undef,s)
  else (.typeError,s)

def hooks (trap : Trap) : Proxies.Hooks Log :=
  { Proxies.inert with
    link := link trap
    lookup := fun h i op => select h i (method op)
    keys := fun s f owner t =>
      if exactCall f owner t then fault .keys s else (.typeError,s)
    read := readTrap trap }

def edits (trap : Trap) : Integrity.Proxy.Hooks Log where
  base := hooks trap
  prevent s _ _ _ := (.typeError,s)
  extensible s _ _ _ := (.typeError,s)
  define s f owner t _ _ :=
    if exactCall f owner t then fault .define s else (.typeError,s)

def deletes (trap : Trap) : Proxies.Presence.Hooks Log where
  link := link trap
  method s i := some (select s i (key "deleteProperty"))
  call s f recv args :=
    match recv,args with
    | .object owner,[.object target,.primitive (.text _)] =>
      if exactCall f owner target then some (fault .remove s) else none
    | _,_ => none

def conversion : Conversion.Operations Log where
  get s i k := Objects.get JSONReviver.noGetters s i k (.object i) s.nodes.length
  callable _ v := decide (v = .object coercerFn)
  call s f self args :=
    if f = .object coercerFn ∧ self = .object coercerId ∧ args = [] then
      some (fault .valueOf s)
    else none

theorem conversion_throws {s : State} (node : s.node coercerId = some coercer)
    (space : s.nodes.length = n+1) :
    Conversion.Ordinary conversion s coercerId .number (fault .valueOf s) := by
  have read : Get JSONReviver.noGetters s coercerId Conversion.valueOfKey
      (.object coercerId) s.nodes.length (.normal (.object coercerFn),s) := by
    rw [space]
    exact ⟨_,.own node (Object.own_put _ _ _),.data⟩
  have picked : Conversion.Attempts conversion s coercerId Conversion.valueOfKey
      (fault .valueOf s) := by
    exact .called (v:=.object coercerFn) (out:=fault (A:=V) .valueOf s)
      (Objects.get_iff.mp read) rfl rfl
  exact .thrown picked

theorem revoked (s : State) (brand : Proxies.Direct Log Bool) (n : Nat) :
    Proxies.Chain.isArray (hooks .revoked) brand s (n+1) proxyId = some (.typeError,s) :=
  (Proxies.Chain.revoked (hooks:=hooks .revoked) (brand:=brand)
    (call:=JSONReviver.noGetters) (k:=Assign.lengthKey) (receiver:=.object proxyId)
    (depth:=n) (h:=s) (i:=proxyId) rfl).1

theorem keys_throw {s : State}
    (chosen : select s handlerId (method .keys) = (.normal (some trapFn),s)) :
    Proxies.keys (hooks .keys) s proxyId = some (fault .keys s) := by
  unfold Proxies.keys
  rw [Proxies.trapped_after_lookup (t:=targetId) (handler:=handlerId) (f:=trapFn) rfl rfl chosen]
  rfl

theorem define_throw {s : State}
    (chosen : select s handlerId (method .define) = (.normal (some trapFn),s))
    (k : Key) (v : V) :
    Integrity.Proxy.define (edits .define) s proxyId k (.full (.fresh v)) =
      some (fault .define s) := by
  unfold Integrity.Proxy.define
  rw [Proxies.trapped_after_lookup (t:=targetId) (handler:=handlerId) (f:=trapFn) rfl rfl chosen]
  rfl

theorem length_throw {s : State}
    (chosen : select s handlerId (method .read) = (.normal (some trapFn),s))
    (n : Nat) :
    Proxies.Chain.read (hooks .length) JSONReviver.noGetters Assign.lengthKey
      (.object proxyId) (n+1) s proxyId = some (fault .length s) := by
  rw [Proxies.Chain.trapped (target:=targetId) (handler:=handlerId)
    (f:=trapFn) rfl rfl chosen]
  unfold Proxies.get
  rw [Proxies.trapped_after_lookup (t:=targetId) (handler:=handlerId) (f:=trapFn) rfl rfl chosen]
  rfl

theorem delete_throw {s : State}
    (chosen : select s handlerId (key "deleteProperty") = (.normal (some trapFn),s))
    (name : Values.Text) :
    Proxies.Removal.run (deletes .remove) s proxyId (.string name) = some (fault .remove s) := by
  apply Proxies.Removal.run_iff.mpr
  refine ⟨rfl,.normal (a:=some trapFn) (t:=s) ?_ ?_⟩
  · exact congrArg some chosen
  · exact .thrown rfl

end JsProof.Test262.JSONTrap
