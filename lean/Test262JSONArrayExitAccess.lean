import Test262JSONArrayExitWorld

/-! Throwing get trap, abrupt ToPrimitive during ToLength, and a
throwing ordinary array-index getter. Reading length uses the same
chain and conversion hooks during setup and value serialization. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONArrayExit
open Objects
open JSONTrap (targetId handlerId trapFn proxyId coercerId State Log)
open GeneratorMeta (V Store)
open Values (Text)

def getter : Calls Log := fun f recv args s =>
  if f = trapFn ∧ recv = .object targetId ∧ args = [] then JSONLive.raised s
  else (.typeError,s)

def getV (site : Site) (s : State) : V → Text → Option (Outcome Log V)
  | .object i,k =>
    Proxies.Chain.read (JSONTrap.hooks site.trap) getter (.string k) (.object i) 4 s i
  | v,k => JSONWriteHeap.read s v k

def ops (site : Site) (source : Store) : JSONSetup.Ops Log where
  writer := { JSONWriteHeap.world source with
    getV := getV site
    isArray := JSONTrap.brand site.trap source
    length := JSONTrap.length site.trap }
  boxedKey _ _ := none
  boxedSpace _ _ := none

theorem indexed_failure {n key s k owner setter e c}
    (found : Search s targetId (.string k) s.nodes.length
      (some ⟨owner,.accessor (some trapFn) setter e c⟩)) :
    getV (.index n key) s (.object targetId) k = some (JSONLive.raised s) := by
  change Objects.get getter s targetId (.string k) (.object targetId) s.nodes.length = _
  exact Objects.get_iff.mp ⟨_,found,.getter⟩

theorem trap_failure {s source}
    (chosen : JSONTrap.select s handlerId (JSONTrap.method .read) = (.normal (some trapFn),s)) :
    (ops .length source).writer.length s proxyId = some (JSONTrap.fault .length s) := by
  change JSONTrap.length .length s proxyId = _
  rw [JSONTrap.length]
  have read := JSONTrap.length_throw chosen 3
  rw [JSONTrap.get,read]
  rfl

theorem conversion_failure {s t source n}
    (read : JSONTrap.get (JSONTrap.hooks .valueOf) s proxyId Assign.lengthKey =
      some (.normal (.object coercerId),t))
    (node : t.node coercerId = some JSONTrap.coercer)
    (size : t.nodes.length = n+1) :
    Conversion.Ordinary JSONTrap.conversion t coercerId .number (JSONTrap.fault .valueOf t) ∧
    (ops .conversion source).writer.length s proxyId = some (JSONTrap.fault .valueOf t) :=
  ⟨JSONTrap.conversion_throws node size,JSONTrap.coerced read node size⟩

def location : Site → Option JSONTrap.Trap
  | .length => some .length
  | .conversion => some .valueOf
  | .index .. => none

abbrev Reply := Outcome Log (Option Text)

def abrupt (site : Site) (s : State) : Reply :=
  JSONLive.raised {s with extra := {s.extra with failed := location site}}

theorem fresh_exception (site : Site) (s : State) :
    abrupt site s =
      (.throwValue (.object s.nodes.length),⟨s.nodes ++ [{prototype := none}],{s.extra with failed := location site}⟩) :=
  rfl

end JsProof.Test262.JSONArrayExit
