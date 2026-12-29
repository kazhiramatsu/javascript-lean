import Test262JSONTrap
import Test262JSONStringProxy
import Test262JSONWrapper
import ObjectArrayDescriptor

/-! Project one closed observation onto the identity slots from JSONTrap.
The proxy has an empty array target. The ordinary array case instead
installs a getter at an array index, including length extension when
needed. The held value and the replacer position are separate. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONArrayExit
open Objects
open JSONTrap (targetId trapFn proxyId State Log)
open GeneratorMeta (V Store)
open Values (Text)
open Objects.Assign (bind_some_iff)

inductive Site where
  | length | conversion | index (size : Nat) (key : Text)
  deriving Repr, Lean.ToExpr

def Site.trap : Site → JSONTrap.Trap
  | .conversion => .valueOf
  | _ => .length

def Site.ref : Site → V
  | .index .. => .object targetId
  | _ => .object proxyId

def fields : Objects.Properties.Fields := {getter := some (some trapFn)}

def descriptor := (Reviver.fresh 0).put Objects.Properties.Field.getter.key
  (.fresh (.object trapFn))

def config : Objects.Properties.Hooks Log :=
  ⟨JSONReviver.noGetters,fun _ i => i == trapFn⟩

def base (n : Nat) := Arrays.build (some 1) n []

theorem accessor_fields (n : Nat) :
    let s := JSONReviver.initial (JSONTrap.realm .length (base n)) ({} : Log)
    let (j,h) := s.allocate descriptor
    Objects.Properties.toDescriptor config h 2 (.object j) = some (.normal fields,h) := by rfl

def indexed (n : Nat) (k : Text) : Option Object := do
  guard (n ≤ 4096)
  let i ← (Key.string k).arrayIndex
  guard (i < 4096)
  Arrays.element (base n) n true (.string k) fields

theorem element {n k o} (ok : indexed n k = some o) :
    (∃ i, (Key.string k).arrayIndex = some i) ∧
    Arrays.Element (base n) n true (.string k) fields o := by
  unfold indexed at ok
  obtain ⟨_,_,ok⟩ := bind_some_iff.mp ok
  obtain ⟨i,read,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := bind_some_iff.mp ok
  exact ⟨⟨i,read⟩,Arrays.element_iff.mp ok⟩

def input : Site → Option Store
  | .index n key => do return JSONTrap.realm .length (← indexed n key)
  | site => some (JSONTrap.realm site.trap (base 0))

inductive Position where
  | direct | nested | field (k : Text)
  | forNull | forArray | forObject
  deriving Repr, Lean.ToExpr

def Position.replacing : Position → Bool
  | .forNull | .forArray | .forObject => true
  | _ => false

structure Args where
  value : V
  replacer : V
  source : Store

def make (input : Store) (o : Object) (replacer : V) : Args :=
  let (id,s) := input.allocate o
  ⟨.object id,replacer,s⟩

def prepare (s : Store) (x : V) : Position → Args
  | .direct => ⟨x,.undef,s⟩
  | .nested => make s (Arrays.build (some 1) 1 [some x]) .undef
  | .field k => make s ((Reviver.fresh 0).put (.string k) (.fresh x)) .undef
  | .forNull => ⟨.primitive .null,x,s⟩
  | .forArray => make s (base 0) x
  | .forObject => make s (Reviver.fresh 0) x

structure Statement where
  site : Site
  path : Position
  expected : JSONTrap.Expected
  deriving Repr, Lean.ToExpr

def args (p : Statement) := (input p.site).map fun s => prepare s p.site.ref p.path

def Args.initial (a : Args) : State := JSONReviver.initial a.source {}

def beforeThrow (a : Args) (path : Position) : State :=
  if path.replacing then a.initial else (a.initial.allocate (Reviver.root 0 a.value)).2

theorem wrapper_time (a : Args) (path : Position) :
    (beforeThrow a path).nodes.length =
      a.initial.nodes.length + (if path.replacing then 0 else 1) := by
  unfold beforeThrow
  cases path <;> first | rfl | exact List.length_append

end JsProof.Test262.JSONArrayExit
