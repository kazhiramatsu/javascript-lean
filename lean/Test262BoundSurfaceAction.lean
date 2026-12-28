import Test262BoundSurfaceHeap

/-! Query scripts observe [[Get]], lineage, the Function tag, saved
assertion values and real exceptions from the inherited thrower.
The right-hand side of a test assignment is evaluated first. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundSurface
open Objects
open Objects.BoundProperties (Restricted)
open Values (Text)

def field (h : Store) (k : Key) : Option V := do
  let (.normal v,_) ← Objects.get invoke h wrapper k (.object wrapper) h.nodes.length | none
  return v

theorem invoke_pure (id : ObjectId) (self : V) (args : List V) (h : Store) :
    (invoke id self args h).2 = h := by
  unfold invoke
  cases h.extra.methods.lookup id with
  | none => rfl
  | some method => cases method <;> rfl

theorem get_pure {h t : Store} {k : Key} {r : Objects.Completion V}
    (ran : Objects.Get invoke h wrapper k (.object wrapper) h.nodes.length (r,t)) : t = h := by
  obtain ⟨found,_,read⟩ := ran
  have stable (d : Option Descriptor) : (readDescriptor invoke h (.object wrapper) d).2 = h := by
    cases d with
    | none => rfl
    | some desc =>
      cases desc with
      | data => rfl
      | accessor g => cases g with
        | none => rfl
        | some id => exact invoke_pure id (.object wrapper) [] h
  rw [← show (r,t).2 = t from rfl,← Objects.read_iff.mp read]
  exact stable _

def typeTag (h : Store) (v : V) :=
  let name := match v with
    | .object i => if callable h i then "function" else "object"
    | _ => DescriptorScripts.typeofValue DescriptorScripts.fresh v
  Objects.Value.primitive (.text (Assignments.ascii name))

def query (h : Store) : Query → Option V
  | .constant d => some (.primitive d)
  | .saved x => h.extra.bindings.lookup x
  | .prototype => some (.object parent)
  | .parent => do
    let (.normal v,_) ← Lineage.direct h wrapper | none
    return v
  | .linked => do return .primitive (.flag (← Lineage.contains h wrapper parent))
  | .extensible => do return .primitive (.flag (← h.node wrapper).extensible)
  | .tag => do
    let tag ← field h Tagging.tagKey
    return Tagging.render (Tagging.builtin false { callable := callable h wrapper }) tag
  | .wrapperType => some (typeTag h (.object wrapper))
  | .field k => field h (.string k)
  | .fieldType k => do return typeTag h (← field h (.string k))
  | .has k => do return .primitive (.flag ((← h.node wrapper).own (.string k)).isSome)

def attempt (h : Store) (k : Key) (v : V) : Option Store := do
  let (.typeError,t) ← Objects.set invoke h wrapper k v (.object wrapper) h.nodes.length | none
  return t

def denied (h : Store) (k : Restricted) : Access → Option Store
  | .read => do
    let (.typeError,t) ← Objects.get invoke h wrapper k.key (.object wrapper) h.nodes.length | none
    return t
  | .write d => attempt h k.key (.primitive d)
  | .writeObject =>
    let (i,t) := h.allocate {prototype := some root}
    attempt t k.key (.object i)

def Denied (h : Store) (k : Restricted) (a : Access) (t : Store) : Prop :=
  match a with
  | .read => Objects.Get invoke h wrapper k.key (.object wrapper) h.nodes.length (.typeError,t)
  | .write d => Objects.Set invoke h wrapper k.key (.primitive d) (.object wrapper)
      h.nodes.length (.typeError,t)
  | .writeObject =>
    let (i,u) := h.allocate {prototype := some root}
    Objects.Set invoke u wrapper k.key (.object i) (.object wrapper) u.nodes.length (.typeError,t)

theorem attempt_iff {h t : Store} {k : Key} {v : V} : attempt h k v = some t ↔
    Objects.Set invoke h wrapper k v (.object wrapper) h.nodes.length (.typeError,t) := by
  rw [Objects.set_iff]
  constructor
  · intro ok
    obtain ⟨⟨r,_⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    cases r <;> cases rest
    exact hit
  · intro ok
    rw [attempt,ok]
    rfl

theorem denied_iff {h t : Store} {k : Restricted} {a : Access} :
    denied h k a = some t ↔ Denied h k a t := by
  cases a with
  | write | writeObject => exact attempt_iff
  | read =>
    rw [denied,Denied,Objects.get_iff]
    constructor
    · intro ok
      obtain ⟨⟨r,_⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
      cases r <;> cases rest
      exact hit
    · intro ok
      rw [ok]
      rfl

end JsProof.Test262.BoundSurface
