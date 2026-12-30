import Test262HarnessSelfMachine

/-!
Model the harness failure path, including the fallback after String()
throws. Message construction uses UTF-16 code units 171 and 187 for
the delimiters in assert.js. The reader limits string literals to the
two strings whose JSON encoding needs no escapes.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessSelf
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack)
open TryCatch (World Action Handler fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def primitive : Datum → Option Text
  | .undef => some (ascii "undefined")
  | .null => some (ascii "null")
  | .flag b => some (ascii (if b then "true" else "false"))
  | .number n =>
    if n = .negZero then some (ascii "-0")
    else if n = .posZero then some [48]
    else if n = .ofNat 1 then some [49]
    else if n = .ofNat 3 then some [51]
    else if n = .nan then some (ascii "NaN")
    else none
  | .text t => if t = [] ∨ t = [115] then some ([34] ++ t ++ [34]) else none
  | _ => none

def objectTag (h : World) (i : ObjectId) : Option Text := do
  let (.normal v,_) ← Objects.get TryCatch.calls h i (.symbol 0) (.object i) h.nodes.length | none
  let tag := match v with
    | .primitive (.text t) => t
    | _ => ascii "Object"
  return ascii "[object " ++ tag ++ [93]

/-- ECMAScript's ToPrimitive uses the string hint first. In this fragment
Object.prototype.toString succeeds. Function.prototype.toString fails
on the non-callable %AsyncFunction.prototype%. -/
def objectString (h : World) (i : ObjectId) : Option (V × World) := do
  let method ← property h (.object i) "toString"
  if method = .object 33 then return (.primitive (.text (← objectTag h i)),h)
  guard (method = .object 34 ∧ callable (.object i) = false)
  make h (.object 14) []

def render (h : World) : V → Option (Text × World)
  | .primitive d => do return (← primitive d,h)
  | .symbol _ => none
  | .object i => do
    let (v,t) ← objectString h i
    match v with
    | .primitive (.text text) => return (text,t)
    | .object _ =>
      guard ((← property t v "name") = str "TypeError")
      return (← objectTag t i,t)
    | _ => none

def failureText (h : World) (op : Operation) (x y : V) : Option (Text × World) := do
  let (a,s) ← render h x
  if op = .truth then return (ascii "Expected true but got " ++ a,s)
  let (b,t) ← render s y
  let expect := if op = .same then "true" else "false"
  return (ascii "Expected SameValue(" ++ [171] ++ a ++ [187,44,32,171] ++ b ++
    [187] ++ ascii ") to be " ++ ascii expect,t)

def compare (op : Operation) (x y : V) : Action := fun h => do
  if returns op x y then normal h
  else
    let (message,s) ← failureText h op x y
    failWith message s

def assertion (strict : Bool) (op : Operation) (left right : Atom) : Action := fun s => do
  let (x,t) ← eval strict s left
  let (y,h) ← eval strict t right
  compare op x y h

theorem meets {op x y} (s : World) (ok : Expects op x y) :
    compare op x y s = some (.normal (some .undef),s) := by
  rw [compare,ite_eq_left ((exact_test ..).mpr ok)]
  rfl

theorem asyncNonCallable :
    callable (.object 28) = false ∧
    property initial (.object 28) "toString" = some (.object 34) ∧
    (render initial (.object 28)).map Prod.fst = some (ascii "[object AsyncFunction]") :=
  ⟨rfl,rfl,rfl⟩

theorem objectFormat :
    (render (initial.allocate plain).2 (.object (initial.allocate plain).1)).map Prod.fst =
      some (ascii "[object Object]") := by rfl

end JsProof.Test262.HarnessSelf
