import Test262ComputedExpression
import Test262ClassAccessors

/-!
Ordinary public properties reuse the class heap, function allocation and
call evaluator. A setter returns to [[Set]], which discards its normal
result. The expression result of a successful assignment is its RHS.
The admitted string keys cannot name any unmodelled intrinsic property of
Object.prototype, Function.prototype or a fresh constructor.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.WithComputed
open Values Objects

private def ascii (s : String) : Text := (bytes s).map Char.toNat

def Prim.string : Prim → Text
  | .undef => ascii "undefined"
  | .null => ascii "null"
  | .flag b => if b then ascii "true" else ascii "false"
  | .natural n => (Nat.toDigits 10 n).map Char.toNat
  | .text units => units

/-- Omitted built-in string properties of Object.prototype,
    Function.prototype and class constructors, including Annex B. A
    literal __proto__ definition also has distinct creation semantics. -/
def reservedKeys : List String :=
  ["prototype","constructor","name","length","arguments","caller","apply","bind","call",
   "hasOwnProperty","isPrototypeOf","propertyIsEnumerable","toLocaleString","toString",
   "valueOf","__proto__","__defineGetter__","__defineSetter__","__lookupGetter__",
   "__lookupSetter__"]

def safeKey (units : Text) : Bool :=
  !reservedKeys.any (fun label => decide (units = ascii label))

private theorem reserved_hit {units : Text} {keys : List String} {label : String}
    (member : label ∈ keys) (same : units = ascii label) :
    keys.any (fun k => decide (units = ascii k)) = true := by
  induction member with
  | head =>
    rw [List.any_cons,decide_eq_true same]
    rfl
  | tail _ _ ih =>
    rw [List.any_cons,ih,Bool.or_true]

theorem outside_builtin {units : Text} (ok : safeKey units = true) {label : String}
    (member : label ∈ reservedKeys) : units ≠ (bytes label).map Char.toNat := by
  intro same
  have hit : reservedKeys.any (fun key => decide (units = ascii key)) = true :=
    reserved_hit member same
  rw [safeKey,hit] at ok
  cases ok

def keyOf (v : Prim) : Option Key :=
  if safeKey v.string then some (.string v.string) else none

def referenceKey (v : Prim) (viaString : Bool) : Option Key :=
  keyOf (if viaString then .text v.string else v)

theorem explicit_string (v : Prim) (viaString : Bool) :
    referenceKey v viaString = keyOf v := by
  cases viaString <;> rfl

def constantBody (v : Prim) : Body := {result := .value (.literal v.datum)}

def calls : Calls Memory := fun id receiver args h =>
  let run := fun (o : ObjectId) (a : Datum) =>
    match applyCode 1 id o a h with
    | some outcome => outcome.map Objects.Value.primitive
    | none => (.typeError,h)
  match receiver,args with
  | .object o, [] => run o .undef
  | .object o, [.primitive v] => run o v
  | _, _ => (.typeError,h)

theorem constant_call {h : Store} {id owner : ObjectId} {v : Prim}
    (code : lookup id h.extra.functions = some ⟨owner,constantBody v⟩)
    (receiver : ObjectId) (args : List Objects.Value) (arity : args = [] ∨ ∃ p, args = [.primitive p]) :
    calls id (.object receiver) args h = (.normal (.primitive v.datum),h) := by
  rcases arity with rfl | ⟨p,rfl⟩
  · simp only [calls,applyCode,code]; rfl
  · simp only [calls,applyCode,code]; rfl

def Method.descriptor (id : ObjectId) (enumerable : Bool) :
    Method → Option Descriptor → Descriptor
  | .ordinary, _ => .data (.object id) true enumerable true
  | .getter, some (.accessor _ s ..) => .accessor (some id) s enumerable true
  | .setter _, some (.accessor g _ ..) => .accessor g (some id) enumerable true
  | .getter, _ => .accessor (some id) none enumerable true
  | .setter _, _ => .accessor none (some id) enumerable true

theorem complementary (g s : ObjectId) (e : Bool) (param : String) (prev : Option Descriptor) :
    Method.descriptor s e (.setter param) (some (Method.descriptor g e .getter prev)) =
      .accessor (some g) (some s) e true ∧
    Method.descriptor g e .getter (some (Method.descriptor s e (.setter param) prev)) =
      .accessor (some g) (some s) e true := by
  cases prev with
  | none => exact ⟨rfl,rfl⟩
  | some d => cases d <;> exact ⟨rfl,rfl⟩

def putMethod (h : Store) (owner target : ObjectId) (key : Key)
    (kind : Method) (body : Body) (enumerable : Bool) : Option Store := do
  let (id,next) := allocateCode owner body h
  let obj ← next.node target
  let desc := kind.descriptor id enumerable (obj.own key)
  return next.setNode target (obj.put key desc)

structure Pending where
  key : Key
  value : Initializer
  deriving Repr

def putField (h : Store) (owner target : ObjectId) (field : Pending) : Option Store := do
  let (v,next) := match field.value with
    | .constant p => (Objects.Value.primitive p.datum,h)
    | .arrow p =>
      let (id,after) := allocateCode owner (constantBody p) h
      (Objects.Value.object id,after)
  let obj ← next.node target
  return next.setNode target (obj.put field.key (.fresh v))

theorem own_field {h : Store} {receiver : ObjectId} {obj : Object}
    (has : h.node receiver = some obj) (owner : ObjectId) (key : Key) (v : Prim) :
    ∃ next : Store, putField h owner receiver ⟨key,.constant v⟩ = some next ∧
      (next.node receiver).bind (·.own key) = some (.fresh (.primitive v.datum)) := by
  let replacement := obj.put key (.fresh (.primitive v.datum))
  refine ⟨h.setNode receiver replacement,?_,?_⟩
  · simp only [putField,has]; rfl
  · rw [Heap.node_setNode has]
    exact Object.own_put obj _ _

theorem getter_result {h : Store} {start id owner receiver : ObjectId} {key : Key}
    {setter : Option ObjectId} {enumerable configurable : Bool} {v : Prim}
    (resolved : search h start key h.nodes.length =
      some (some ⟨owner,.accessor (some id) setter enumerable configurable⟩))
    {home} (code : lookup id h.extra.functions = some ⟨home,constantBody v⟩) :
    Objects.get calls h start key (.object receiver) h.nodes.length =
      some (.normal (.primitive v.datum),h) := by
  rw [Objects.get,resolved]
  exact congrArg some (constant_call code receiver [] (.inl rfl))

theorem setter_result {h next : Store} {start id owner receiver : ObjectId} {key : Key}
    {getter : Option ObjectId} {enumerable configurable : Bool} {rhs result : Objects.Value}
    (resolved : search h start key h.nodes.length =
      some (some ⟨owner,.accessor getter (some id) enumerable configurable⟩))
    (returned : calls id (.object receiver) [rhs] h = (.normal result,next)) :
    strictSet calls h start key rhs (.object receiver) h.nodes.length =
      some (.normal rhs,next) := by
  rw [strictSet,Objects.set,resolved]
  change (some (Outcome.map (fun _ => true) (calls id (.object receiver) [rhs] h))).map
    (strictResult rhs) = _
  rw [returned]
  rfl

/-- A setter closure sees the actual receiver and argument. It returns
    undefined, and [[Set]] exposes the RHS and the updated outer var. -/
theorem capturing_set {h : Store} {start id owner receiver : ObjectId} {key : Key}
    {getter : Option ObjectId} {enumerable configurable : Bool} (rhs : Datum)
    (resolved : search h start key h.nodes.length =
      some (some ⟨owner,.accessor getter (some id) enumerable configurable⟩))
    {home} (closed : lookup id h.extra.functions = some ⟨home,captureBody⟩) :
    strictSet calls h start key (.primitive rhs) (.object receiver) h.nodes.length =
      some (.normal (.primitive rhs),saved h rhs) := by
  apply setter_result (result := .primitive .undef) resolved
  simp only [calls,Classes.capture_call 0 h home receiver id rhs closed]
  rfl

end JsProof.Test262.Classes.WithComputed
