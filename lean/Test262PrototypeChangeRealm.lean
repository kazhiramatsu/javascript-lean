import ObjectPrototypeChangeRules
import ObjectLineage
import ObjectIntegrityOrdinary
import ObjectBoundProperties
import ObjectStringRequire
import Test262Descriptor

/-! Separate the normative optional legacy accessor from the
unconditional Object and Reflect operations. Only the optional realm
installs it on the immutable-prototype intrinsic. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeChange
open Objects
open DescriptorScripts (Store State V root)
open Assignments (ascii)
open Objects.Prototypes (legacyKey)

def arrayProto := 1
def getter := 2
def setter := 3
def functionProto := 4
def method (write : Bool) := if write then setter else getter
def legacy := Descriptor.accessor (some getter) (some setter) false true

def intrinsic (write : Bool) : Object :=
  let length := if write then 1 else 0
  let name := ascii (if write then "set " else "get ") ++ ascii "__proto__"
  {prototype := some functionProto,properties :=
    [(BoundProperties.lengthKey,BoundProperties.length length),
     (BoundProperties.nameKey,BoundProperties.name name)]}

def start (optional : Bool) : Store :=
  let head : Object := if optional then ({} : Object).put legacyKey legacy else {}
  ⟨[head,Arrays.build (some root) 0 [],intrinsic false,intrinsic true,
    DescriptorScripts.normalObject],{}⟩

theorem installed :
    ((start true).node root).bind (fun o => o.own legacyKey) = some legacy ∧
    ((start false).node root).bind (fun o => o.own legacyKey) = none := by
  exact ⟨rfl,rfl⟩

-- The shared dynamic key reader omits this name in its standard
-- realm. Here the key is the exact intrinsic name and the receiver
-- is the actual root, so use the ordinary descriptor branch directly.
def snapshot (h : Store) : Option (Outcome State V) := do
  let o ← h.node root
  match o.own legacyKey with
  | some d => return DescriptorScripts.allocate h (DescriptorScripts.attributes d)
  | none => return (.normal .undef,h)

theorem captured_descriptor {h : Store} (node : h.node root = some o)
    (got : o.own legacyKey = some d) :
    snapshot h = some (DescriptorScripts.allocate h (DescriptorScripts.attributes d)) := by
  unfold snapshot
  rw [node]
  change (match o.own legacyKey with
    | some desc => some (DescriptorScripts.allocate h (DescriptorScripts.attributes desc))
    | none => some (.normal .undef,h)) = _
  rw [got]

def project (h : Store) (i : ObjectId) (write : Bool) : Option V := do
  let o ← h.node i
  let .data v .. ← o.own (.string (ascii (if write then "set" else "get"))) | none
  return v

def extract (h : Store) (write : Bool) : Option (V × Store) := do
  let (.normal (.object i),t) ← snapshot h | none
  let v ← project t i write
  guard (decide (v = .object (method write)))
  return (v,t)

theorem realm_specific (write : Bool) :
    (extract (start true) write).map Prod.fst = some (.object (method write)) ∧
    extract (start false) write = none := by
  cases write <;> exact ⟨rfl,rfl⟩

theorem extracted (ok : extract h write = some (v,t)) :
    ∃ i, snapshot h = some (.normal (.object i),t) ∧
      project t i write = some v ∧ v = .object (method write) := by
  unfold extract at ok
  obtain ⟨⟨result,u⟩,made,more⟩ := Assign.bind_some_iff.mp ok
  cases result with
  | typeError | throwValue _ => cases more
  | normal value =>
    cases value with
    | symbol | primitive => cases more
    | object i =>
      obtain ⟨_,got,more⟩ := Assign.bind_some_iff.mp more
      obtain ⟨same,done⟩ := DescriptorScripts.guard_then.mp more
      cases done
      exact ⟨i,made,got,of_decide_eq_true same⟩

def readProto (h : Store) : V → Option (Outcome State V)
  | .object i => Lineage.direct h i
  | .primitive .undef | .primitive .null => some (.typeError,h)
  | _ => none

def invalid (h : Store) : Outcome State V :=
  (.typeError,{h with extra := {h.extra with invalid := true}})

def invokeWith (setLink : Prototypes.Change.Setter State) : Calls State := fun f receiver args h =>
  if f == setter then
    (Prototypes.Change.runWith setLink .legacy h receiver (args.head?.getD .undef)).getD (invalid h)
  else if f == getter then (readProto h receiver).getD (invalid h)
  else invalid h

def invoke := invokeWith (Prototypes.Change.update root)

def assignWith (setLink : Prototypes.Change.Setter State) (h : Store) (base i : ObjectId) (v : V) :
    Option (Outcome State V) := do
  let some ⟨found,desc⟩ ← search h base legacyKey h.nodes.length | none
  guard (decide (found = root) && decide (desc = legacy))
  strictSet (invokeWith setLink) h base legacyKey v (.object i) h.nodes.length

theorem assigned (ok : assignWith rules h base i v = some out) :
    Search h base legacyKey h.nodes.length (some ⟨root,legacy⟩) ∧
    ∃ raw, Set (invokeWith rules) h base legacyKey v (.object i) h.nodes.length raw ∧
      out = strictResult v raw := by
  obtain ⟨hit,whereAt,more⟩ := Assign.bind_some_iff.mp ok
  cases hit with
  | none => cases more
  | some hit =>
    obtain ⟨id,desc⟩ := hit
    obtain ⟨yes,more⟩ := DescriptorScripts.guard_then.mp more
    obtain ⟨idEq,descEq⟩ := Bool.and_eq_true_iff.mp yes
    rw [of_decide_eq_true idEq,of_decide_eq_true descEq] at whereAt
    refine ⟨search_iff.mpr whereAt,?_⟩
    change strictSet (invokeWith rules) h base legacyKey v (.object i) h.nodes.length = some out at more
    rw [strictSet] at more
    cases executed : set (invokeWith rules) h base legacyKey v (.object i) h.nodes.length with
    | none => rw [executed] at more;cases more
    | some raw =>
      rw [executed] at more
      exact ⟨raw,set_iff.mpr executed,(Option.some.inj more).symm⟩

-- Selecting this inherited accessor either calls the setter or throws.
-- A false internal result cannot be silently discarded by sloppy code.
theorem assignment_not_false (ok : assignWith rules h base i v = some out) :
    ∀ t, set (invokeWith rules) h base legacyKey v (.object i) h.nodes.length ≠
      some (.normal false,t) := by
  obtain ⟨found,_⟩ := assigned ok
  intro t
  unfold Objects.set
  rw [found.run]
  change some (Outcome.map (fun _ => true)
    (invokeWith rules setter (.object i) [v] h)) ≠ some (.normal false,t)
  cases invokeWith rules setter (.object i) [v] h with
  | mk result after => cases result <;> intro eq <;> cases eq

end JsProof.Test262.PrototypeChange
