import Test262JSONStringProxySlot
import Test262JSONTrapVisit

/-! Closed handlers without captured mutable state. A missing trap
uses the ordinary proxy forwarding rules. The receiver retained by
Chain.read may be an outer transparent proxy. Neither accepted get
body reads that receiver. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONStringProxy
open Objects
open GeneratorMeta (V num)
open Values (Text)
open JSONStringRealm (State Facts)

abbrev Table := List Slot

def findProxy (slots : Table) (i : ObjectId) : Option Slot :=
  slots.find? (fun e => decide (e.proxy = i))

def findHandler (slots : Table) (owner : ObjectId) : Option Slot :=
  slots.find? (fun e => decide (e.owner = owner))

def link (slots : Table) (i : ObjectId) : Proxies.Link :=
  match findProxy slots i with
  | none => .ordinary
  | some entry => entry.link

def selected (slots : Table) (owner target fn : ObjectId) (m : Proxies.Method) :
    Option Style := do
  let e ← findHandler slots owner
  guard (e.target = target ∧ e.fn m = some fn)
  return e.style

def answer (h : State) (style : Option Style) (k : Key) : Outcome Facts V :=
  match style with
  | some (.object _ n ..) => (.normal (num n),h)
  | some (.index n) =>
    if k = Assign.lengthKey then (.normal (num n),h)
    else match k with
      | .symbol _ => (.typeError,h)
      | .string text =>
        match NumericText.toNumber text with
        | some value => (.normal (.primitive (.number value)),h)
        | none => (.typeError,h)
  | _ => (.typeError,h)

def hooks (slots : Table) : Proxies.Hooks Facts :=
  { Proxies.inert with
    link := fun _ i => link slots i
    lookup := fun h owner m =>
      match findHandler slots owner with
      | none => (.typeError,h)
      | some e => (.normal (e.fn m),h)
    keys := fun h fn owner t =>
      match selected slots owner t fn .keys with
      | some (.object fields ..) => (.normal (fields.map Key.string),h)
      | _ => (.typeError,h)
    own := fun h fn owner t _ =>
      match selected slots owner t fn .own with
      | some (.object _ _ n w e c) => (.normal (.full (.data (num n) w e c)),h)
      | _ => (.typeError,h)
    read := fun h fn owner t k _ => answer h (selected slots owner t fn .read) k }

def depth (slots : Table) := slots.length+1

-- A receiver may be wrapped multiple times. Exclude unknown inherited
-- intrinsic reads and any key not covered by the Number conversion
-- fragment before invoking a trap. The fallback in answer for an
-- unsupported numeric conversion is unreachable on this path.
def getV (slots : Table) (h : State) : V → Text → Option (Outcome Facts V)
  | .object i,k => do
    guard (!JSONStringRealm.inherited k && (NumericText.toNumber k).isSome)
    Proxies.Chain.read (hooks slots) JSONReviver.noGetters (.string k) (.object i) (depth slots) h i
  | v,k => JSONWriteHeap.read h v k

def brand (slots : Table) (source : State) (h : State) (i : ObjectId) :=
  Proxies.Chain.isArray (hooks slots) (JSONReviver.arrayTag (JSONStringRealm.captured source))
    h (depth slots) i

def length (slots : Table) (h : State) (i : ObjectId) :=
  Reviver.thenDo (getV slots h (.object i) (GeneratorMeta.ascii "length")) JSONTrap.exactLength

def ops (slots : Table) (source : State) : JSONSetup.Ops Facts :=
  { JSONStringRealm.ops source with writer :=
    { JSONStringRealm.writer source with
      getV := getV slots
      isArray := brand slots source
      length := length slots
      keys := Proxies.ChainOwn.names (hooks slots) (depth slots) } }

theorem reads_numeric {n : Nat} {key : Text} {number : Values.Number} (s : State)
    (nonlength : Key.string key ≠ Assign.lengthKey)
    (conversion : NumericText.toNumber key = some number) :
    answer s (some (.index n)) (.string key) = (.normal (.primitive (.number number)),s) := by
  rw [answer,ite_eq_right nonlength]
  rw [conversion]

theorem calls_length (s : State) (n : Nat) :
    answer s (some (.index n)) Assign.lengthKey = (.normal (num n),s) := by
  rfl

theorem transparent {slots : Table} {h i t owner k receiver n}
    (live : link slots i = .live t owner)
    (empty : (findHandler slots owner).map Slot.style = some .blank) :
    Proxies.Chain.read (hooks slots) JSONReviver.noGetters k receiver (n+1) h i =
      Proxies.Chain.read (hooks slots) JSONReviver.noGetters k receiver n h t := by
  apply Proxies.Chain.forwarded live
  cases handler : findHandler slots owner with
  | none => rw [handler] at empty; cases empty
  | some e =>
    rw [handler] at empty
    have eq : e.style = .blank := Option.some.inj empty
    unfold hooks
    dsimp only
    rw [handler]
    dsimp only
    rw [Slot.fn,eq]

theorem revoked_get {slots : Table} {i} (dead : link slots i = .revoked) (h : State) :
    getV slots h (.object i) JSONWrite.field = some (.typeError,h) := by
  have stop := (Proxies.Chain.revoked (hooks := hooks slots) (h := h) (i := i)
    (depth := slots.length) (call := JSONReviver.noGetters)
    (k := .string JSONWrite.field) (receiver := .object i)
    (brand := JSONReviver.arrayTag (JSONStringRealm.captured h)) dead).2
  exact stop

theorem revoked_brand {slots : Table} {i} (dead : link slots i = .revoked) (s h : State) :
    brand slots s h i = some (.typeError,h) := by
  unfold brand depth
  rw [Proxies.Chain.isArray]
  change (hooks slots).link h i = .revoked at dead
  rw [dead]

end JsProof.Test262.JSONStringProxy
