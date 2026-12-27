import Test262ArgumentProbeSyntax

/-! A projected realm with Object.prototype, Object, the current
function, the array iterator method and %ThrowTypeError%. Only the
last object can be reached as a getter or setter. Each call receives
a fresh arguments object with no nonempty parameter map. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentProbes
open Objects DescriptorScripts

def constructorKey := Key.string (Assignments.ascii "constructor")
def ctor : ObjectId := 1
def fn : ObjectId := 2
def iter : ObjectId := 3
def poison : ObjectId := 4
def arg : ObjectId := 5

def initial : Store :=
  let proto := ({} : Object).put constructorKey (.data (.object ctor) true false true)
  let obj := normalObject.put prototypeKey (.data (.object root) false false false)
  ⟨[proto,obj,normalObject,normalObject,{ normalObject with extensible := false }],{}⟩

def activation (strict : Bool) (vs : List V) : Store :=
  let o := Arguments.visible root vs
  (initial.allocate (ArgumentScripts.withMethods strict o (if strict then poison else fn) iter)).2

def invoke : Calls State := fun f _ _ h =>
  if f == poison then (.typeError,h)
  else (.typeError,{ h with extra := { h.extra with invalid := true } })

def read (h : Store) (i : ObjectId) (k : Key) : Option (Outcome State V) :=
  Objects.get invoke h i k (.object i) h.nodes.length

def put (strict : Bool) (h : Store) (i : ObjectId) (slot : Slot) (v : V) :
    Option (Outcome State V) := do
  let result ← Objects.set invoke h i slot.key v (.object i) h.nodes.length
  return if strict then strictResult v result else result.map (fun _ => v)

def remove (strict : Bool) (h : Store) (slot : Slot) : Option (Outcome State V) := do
  let result ← Test262.Properties.delete h arg slot.key
  match result with
  | (.normal false,t) => return (if strict then .typeError else .normal (boolean false),t)
  | _ => return result.map boolean

def nestedScope (h : Store) (names : List String) : Store :=
  let outer := bindName h "arguments" .undef
  ArgumentScripts.parameters (bindName outer "arguments" (.object arg)) names []

def run (strict : Bool) (h : Store) : Operation → Option (Outcome State V)
  | .escape => some (.normal (.object arg),h)
  | .read slot => read h arg slot.key
  | .own slot => do
    let o ← h.node arg
    return (.normal (boolean (o.own slot.key).isSome),h)
  | .hidden slot => do
    let names ← keys h arg [] h.nodes.length
    return (.normal (boolean (!names.contains slot.key)),h)
  | .erase slot => remove strict h slot
  | .replace slot v => do
    let result ← put strict h arg slot (← scalarValue v)
    return result.map (fun _ => .object arg)
  | .nested names => do
    guard (!strict)
    let t := nestedScope h names
    let inner ← DescriptorScripts.lookup t "arguments"
    read t (← receiver t inner) Assign.lengthKey
  | .constructorPrototype => do
    let result ← read h arg constructorKey
    result.bind fun v t => do read t (← receiver t v) prototypeKey

def Expected.eval : Expected → Option V
  | .fn => some (.object ArgumentProbes.fn)
  | .rootObject => some (.object root)
  | .value v => scalarValue v

def abrupt : Objects.Completion V → Bool
  | .typeError => true
  | _ => false

def verify (helper strict : Bool) (test : Check) (result : Outcome State V) : Option Bool := do
  let (c,h) := result
  guard (!h.extra.invalid)
  if let .throws := test then return abrupt c
  let .normal v := c | return false
  match test with
  | .throws => return false
  | .completes => return true
  | .truthy => return Objects.Properties.truthy v
  | .same expected => return strictEq v (← expected.eval)
  | .field slot expected =>
    let (.normal actual,t) ← read h (← receiver h v) slot.key | return false
    guard (!t.extra.invalid)
    return strictEq actual (← expected.eval)
  | .verifyEnumerable slot expected =>
    guard helper
    let i ← receiver h v
    let o ← h.node i
    let d ← o.own slot.key
    let observed ← enumerable h i slot.key
    return d.enumerable == expected && observed == expected
  | .throwsOnWrite slot =>
    let i ← receiver h v
    let (j,t) := h.allocate normalObject
    let (out,u) ← put strict t i slot (.object j)
    guard (!u.extra.invalid)
    return abrupt out

def observe (strict helper : Bool) (p : Probe) : Option Bool := do
  let values ← p.actuals.mapM scalarValue
  guard (decide (values.length ≤ Arrays.maxLength))
  let result ← run strict (activation strict values) p.operation
  verify helper strict p.check result

def all (strict helper : Bool) : Program → Bool
  | [] => true
  | p::ps => (observe strict helper p).getD false && all strict helper ps

def check (m : Modes) (helper : Bool) (p : Program) : Bool :=
  !p.isEmpty && (!m.includes false || all false helper p) && (!m.includes true || all true helper p)

end JsProof.Test262.ArgumentProbes
