import ObjectSuppressedCall
import Test262ResourceEffectRealm
import Test262StringState
import Test262ResourceSymbolsWorld

/-! A projection of the intrinsics for the SuppressedError tests. The original constructor inherits from Error and its prototype object inherits from Error.prototype. Both remain distinct from the prototype of a newly constructed instance. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Suppression
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

abbrev Slots := Resources.Slots ResourcePromise.Data
abbrev Ops := Suppressed.Ops ResourcePromise.Data
def primitiveSymbol := ResourceSymbols.liftId Symbols.Constant.toPrimitive.id

def holder (c e : ObjectId) : Object :=
  let proto : Object := {prototype := some e}
  ((proto.put (key "constructor") (native c)).put (key "message")
    (Resources.hidden (str ""))).put (key "name") (Resources.hidden (str "SuppressedError"))

def realm : World :=
  let h := ResourceEffect.realm .sync
  let ctor := {ResourceStack.ctor 39 with prototype := some 40}
  let h := (h.setNode 38 ctor).setNode 39 (holder 38 41)
  let h := h.setNode 15 (((h.node 15).getD {}).put (key "getOwnPropertyNames") (native 43))
  let h := h.setNode 0 (({} : Object).put (key "hasOwnProperty") (native 44))
  let h := h.setNode 2 (((h.node 2).getD {}).put (key "Proxy") (native 46))
  let h := h.setNode 19 (ResourceStack.symbols.put (key "toPrimitive") (fixed (.symbol primitiveSymbol)))
  let s := {h.extra.store with functions := [43,44,46,47] ++ h.extra.store.functions}
  let h := h.setNode 31 (((h.node 31).getD {}).put (key "indexOf") (native 47))
  -- Slot 45 is the private lexical environment for the mutable message flag.
  { nodes := h.nodes ++ [ResourceStack.fn,ResourceStack.fn,{},ResourceStack.fn,ResourceStack.fn]
    extra := {h.extra with store := s} }

theorem intrinsics :
    load .sync realm 2 "SuppressedError" = some (.object 38) ∧
    load .sync realm 38 "prototype" = some (.object 39) ∧
    load .sync realm 39 "constructor" = some (.object 38) ∧
    load .sync realm 40 "prototype" = some (.object 41) ∧
    (realm.node 38).bind Object.prototype = some 40 ∧
    (realm.node 39).bind Object.prototype = some 41 ∧
    realm.nodes.length = 48 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def read (h : World) (i : ObjectId) (field : String) := load .sync h i field

def expect (h : World) (i : ObjectId) (field : String) (v : V) : Option Unit :=
  guard (read h i field = some v)

theorem expected {h i field v} (ok : expect h i field v = some ()) : Reads .sync h i field v := by
  unfold expect at ok
  by_cases eq : read h i field = some v
  · exact load_iff.mp eq
  · simp [guard,eq] at ok

abbrev Invoke := World → V → V → List V → Option (Outcome Slots V)

def conversion (call : Invoke) : Conversion.Operations Slots where
  get h i k := Objects.get (ResourceStack.calls .sync) h i k (.object i) h.nodes.length
  callable h v := match v with
    | .object i => callable h i
    | _ => false
  call := call

def ordinary (h : World) (call : Invoke := fun _ _ _ _ => none) : Ops where
  original := 38
  proxies := Proxies.inert
  target := ⟨ResourceStack.calls .sync,fun _ => some ResourceNewTarget.localRealm,h.nodes.length⟩
  fallback := fun _ => 39
  strings := ⟨StringScripts.codec,conversion call,primitiveSymbol,fun _ _ => none⟩

def create (ops : Ops) (target : Option ObjectId) (a : Suppressed.Args) (h : World) :
    Option (ObjectId × World) := do
  expect h 2 "SuppressedError" (.object ops.original)
  let (.normal i,t) ← Suppressed.construct ops target a h | none
  return (i,t)

theorem created {ops target a h i t} (ok : create ops target a h = some (i,t)) :
    Reads .sync h 2 "SuppressedError" (.object ops.original) ∧
    Suppressed.Constructed ops target a h (.normal i,t) := by
  obtain ⟨⟨⟩,start,run⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨out,u⟩,hit,last⟩ := Assign.bind_some_iff.mp run
  cases out <;> cases last
  exact ⟨expected start,Suppressed.construct_iff.mp hit⟩

end JsProof.Test262.Suppression
