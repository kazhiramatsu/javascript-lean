import ObjectBufferProtection
import Test262BufferMetaRealm

/-!
Resolve the selected intrinsic and distinguish the view from its backing buffer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferBrand
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock
open JsProof.Test262.GeneratorMeta (World key str num flag fn hidden objectProto functionProto)

inductive Group where
  | objects | primitives | shared
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  method : Method
  group : Group
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.helper (p : Program) : Bool := p.method != .getter

def proto := 2
def callee := 3
def inheritedCall := 4

def field : Method → Descriptor
  | .getter => .accessor (some callee) none false true
  | .slice | .transfer => .data (.object callee) true false true

/-- IDs 5–9 denote an ordinary object, array, function, Int8Array and DataView.
The views point to distinct backing buffers 10, 11. The SAB is 12. IDs 13–15
describe arguments whose valueOf methods could write to the coercion log. -/
def initial (method : Method) (helpers : GeneratorMeta.Helpers := .plain) : World :=
  { helpers
    slots := [(proto,.plain),(callee,.builtIn),(inheritedCall,.builtIn),(7,.ordinary)]
    heap := ⟨[{},fn objectProto "" 0 [hidden "call" (.object inheritedCall) true],
      {prototype := some 0,properties := [(key method.name,field method)]},
      fn functionProto method.title method.arity,fn functionProto "call" 1,
      {prototype := some 0},{},fn functionProto "" 0,{},{},
      {prototype := some proto},{prototype := some proto},{},{},{},{}],()⟩ }

def lookup : Objects.Value → Option Buffer
  | .object 10 | .object 11 => some ⟨.array 8 none,false⟩
  | .object 12 => some ⟨.shared 4 none,false⟩
  | _ => none

def viewed : Objects.Value → Option Objects.Value
  | .object 8 => some (.object 10)
  | .object 9 => some (.object 11)
  | _ => none

theorem no_forward {v w} (h : viewed v = some w) :
    lookup v = none ∧ lookup w = some ⟨.array 8 none,false⟩ := by
  unfold viewed at h
  split at h <;> cases h <;> exact ⟨rfl,rfl⟩

def arguments : Method → List Objects.Value
  | .getter => []
  | .slice => [.object 13,.object 14]
  | .transfer => [.object 15]

inductive Origin where
  | borrow (value : Objects.Value)
  | prototype
  | direct
  deriving Repr, DecidableEq

def Origin.receiver : Origin → Objects.Value
  | .borrow v => v
  | .prototype => .object proto
  | .direct => .undef

/-- Symbol and Symbol.for are distinct identities. The immutable-enabled
script hosts have Symbol, Symbol.for and BigInt, so no row is elided. -/
def Group.inputs : Group → List Objects.Value
  | .objects => [.object 5,.object 6,.object 7,.object proto,.object 8,.object 9]
  | .primitives => [.undef,.primitive .null,num 42,str "1",flag true,flag false,
      .symbol 0,.symbol 1,.primitive (.big 1)]
  | .shared => [.object 12]

def Group.attempts (g : Group) : List Origin :=
  g.inputs.map Origin.borrow ++ (if g = .objects then [.prototype,.direct] else [])

def Program.count (p : Program) : Nat :=
  1 + p.group.attempts.length * (if p.helper then 2 else 1)

/-- Ordinary Get can only invoke the accessor. Bounds and length coercions
are unreachable on this path. Method calls are checked separately. -/
def call : Method → Calls Unit
  | .getter,3,x,_,h => invoke
      ⟨fun _ s => (.normal .undef,s),fun _ s => (.normal .undef,s)⟩
      .getter (lookup x) h
  | _,_,_,_,h => (.typeError,h)

/-- For the getter extract the field via FromPropertyDescriptor. For a
method read the data property itself. -/
def extract (h : World) (m : Method) : Option (ObjectId × World) := do
  let (base,k,t) ← if m = .getter then do
    let (id,t) ← BufferMeta.descriptor h proto (key m.name)
    pure (id,key "get",t)
  else pure (proto,key m.name,h)
  let (.normal (.object f),heap) ← Objects.get (call m) t.heap base k (.object base) 1 | none
  guard (t.role f).callable
  return (f,{t with heap := heap})

def prepare (m : Method) : World :=
  match m with
  | .getter =>
    ((initial .getter).fresh .plain
      { prototype := some objectProto
        properties := [(key "get",.fresh (.object callee)),(key "set",.fresh .undef),
          (key "enumerable",.fresh (flag false)),(key "configurable",.fresh (flag true))] }).2
  | _ => initial m

theorem extracted (m : Method) :
    extract (initial m) m = some (callee,prepare m) ∧
    ((prepare m).role callee).callable = true ∧
    ((prepare m).role callee).constructible = false := by
  cases m <;> exact ⟨rfl,rfl,rfl⟩

theorem call_lookup (m : Method) :
    Get (call m) (prepare m).heap callee (key "call") (.object callee) 2
      (.normal (.object inheritedCall),(prepare m).heap) := by
  cases m <;> exact get_iff.mpr rfl

theorem accessed_prototype :
    Get (call .getter) (prepare .getter).heap proto (key "immutable") (.object proto) 1
      (.typeError,(prepare .getter).heap) := get_iff.mpr rfl

end JsProof.Test262.BufferBrand
