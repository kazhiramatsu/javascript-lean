import Test262JSONTrapVisit
import ObjectProxySet

/-! Data-only indexed writes performed by the reviver. The ordinary
proxy [[Set]] model handles record targets. For arrays with no set,
getOwnPropertyDescriptor or defineProperty trap, write through to
the array target and update its length when necessary. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONTrap
open Objects
open Values (Text)
open GeneratorMeta (V Store)

def missing (s : State) (owner : ObjectId) (op : Proxies.Method) :=
  match (select s owner (method op)).1 with
  | .normal none => true
  | _ => false

def destination (ops : Proxies.Hooks Log) (s : State) (i : ObjectId) : Option ObjectId :=
  match ops.link s i with
  | .ordinary => some i
  | .revoked => none
  | .live target owner =>
    if ops.link s target = .ordinary ∧ missing s owner .write = true ∧
        missing s owner .own = true ∧ missing s owner .define = true then some target
    else none

def element (s : State) (j : ObjectId) (o : Object) (k : Key) (v : V) :
    Option (Outcome Log Bool) := do
  let (n,w) ← Arrays.lengthOf o
  let (success,next) := Arrays.writeElement o n w k v
  return (.normal success,s.setNode j next)

theorem grew {s : State} {j o k v n a} (length : Arrays.lengthOf o = some (n,true))
    (index : k.arrayIndex = some a) (extendsHere : n ≤ a)
    (replace : o.replacement k v = some (.fresh v)) :
    ∃ next, element s j o k v = some (.normal true,s.setNode j next) ∧
      Arrays.lengthOf next = some (a+1,true) ∧ next.own k = some (.fresh v) := by
  have step := Arrays.write_extend index extendsHere replace
  have size := Arrays.write_length (Arrays.index_ne_length index) length step
  rw [Arrays.eligible_iff.mpr ⟨a,index,extendsHere⟩,index] at size
  refine ⟨_,?_,size,(Arrays.write_readback step).trans replace⟩
  rw [element,length]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [step]
  rfl

def put (ops : Proxies.Hooks Log) (s : State) (i : ObjectId) (slot : Nat) (v : V) :
    Option State := do
  guard (slot < 4096)
  let key := Assign.indexKey slot
  guard (key.arrayIndex = some slot)
  let j ← destination ops s i
  let o ← s.node j
  let (.normal true,t) ←
    (if o.prototype = some 1 then element s j o key v
    else Proxies.set ops JSONReviver.noGetters s i key v (.object i)) | none
  return t

def inject (onText : Option Text) (value : V) : Bool :=
  match onText with
  | none => true
  | some s => decide (value = .primitive (.text s))

def callback (p : Program) (s : State) (i : ObjectId) (k : Text) (v : V) :
    Option (Outcome Log V) := do
  let log := (i,k) :: s.extra.returns
  if inject p.whenText v then
    let t ← put (hooks p.trap) s i p.slot (.object proxyId)
    let writes := i :: t.extra.writes
    return (.normal (if p.whenText.isSome then v else .undef),
      {t with extra := {t.extra with returns := log, writes := writes}})
  return (.normal v,{s with extra := {s.extra with returns := log}})

theorem silent {p : Program} {v : V} (skip : inject p.whenText v = false)
    (s : State) (i : ObjectId) (k : Text) :
    callback p s i k v =
      some (.normal v,{s with extra := {s.extra with returns := (i,k)::s.extra.returns}}) := by
  rw [callback,skip]
  rfl

def world (p : Program) (source : Store) : Reviver.Ops Log where
  get s i k := get (hooks p.trap) s i (.string k)
  isArray := brand p.trap source
  length := length p.trap
  keys := names (hooks p.trap)
  remove s i k := Proxies.Removal.run (deletes p.trap) s i (.string k)
  createData := create p.trap source
  call s i k v _ := callback p s i k v

theorem independent (p : Program) (source : Store) :
    Reviver.Independent (world p source) := fun _ _ _ _ _ => rfl

end JsProof.Test262.JSONTrap
