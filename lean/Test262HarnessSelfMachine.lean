import Test262HarnessSelfValue

/-!
A projected realm for assert.js and sta.js. Error instances inherit constructor
through their actual prototype. The global intrinsic, local function and
foreign intrinsic TypeError use disjoint identities 14, 20 and 22. Only the
descriptor fields read or assigned by this fragment are represented.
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

open TryCatch (field global)

def ctor (name : String) (proto : Nat) : Object :=
  {prototype := some 27,properties := [field "name" (str name), field "prototype" (.object proto)]}

def back (i parent : Nat) : Object :=
  {prototype := some parent, properties := [field "constructor" (.object i)]}

def names : List (String × Nat) :=
  [("Test262Error",2),("Error",4),("EvalError",6),("RangeError",8),
   ("ReferenceError",10),("SyntaxError",12),("TypeError",14),("URIError",16)]

def initial : World :=
  let globals := names.map (fun p => global p.1 (.object p.2)) ++
    [global "$DONOTEVALUATE" (.object 25)]
  ⟨[{properties := [field "toString" (.object 33)]}, {prototype := some 0,properties := globals},
    {prototype := some 27,properties :=
      [field "name" (str "Test262Error"),field "prototype" (.object 3),
       field "thrower" (.object 24)]},
    {prototype := some 0,properties :=
      [field "constructor" (.object 2),field "toString" (.object 26)]},
    ctor "Error" 5,back 4 0,ctor "EvalError" 7,back 6 5,ctor "RangeError" 9,back 8 5,
    ctor "ReferenceError" 11,back 10 5,ctor "SyntaxError" 13,back 12 5,
    ctor "TypeError" 15,
    {prototype := some 5,properties :=
      [field "constructor" (.object 14),field "name" (str "TypeError")]},ctor "URIError" 17,back 16 5,
    ctor "MyError" 19,back 18 0,ctor "TypeError" 21,back 20 0,
    {prototype := some 30,properties :=
      [field "name" (str "TypeError"),field "prototype" (.object 23)]},back 22 31,
    {prototype := some 27},{prototype := some 27},{prototype := some 27},
    {prototype := some 0, properties := [field "toString" (.object 34)]},
    {prototype := some 27,properties := [(.symbol 0,.data (str "AsyncFunction") false false true)]},
    {prototype := some 32,properties := [field "TypeError" (.object 22)]},
    {prototype := some 32},{prototype := some 32},{},
    {prototype := some 27},{prototype := some 27}],⟨[],[]⟩⟩

def createVar (name : String) (h : World) : Option World := do
  let o ← h.node 1
  guard ((o.own (key name)).isNone)
  let slot := global name .undef
  return h.setNode 1 {o with properties := slot::o.properties}

def declare (strict : Bool) (name : String) (v : V) (s : World) : Option World := do
  let h ← createVar name s
  write strict name v h

def make (s : World) (f : V) (props : List (Key × Descriptor)) : Option (V × World) := do
  let .object i := f | none
  guard (decide (2 ≤ i ∧ i ≤ 22) && i % 2 == 0)
  let .object p ← property s f "prototype" | none
  let (id,t) := s.allocate {prototype := some p,properties := props}
  return (.object id,t)

def failWith (message : Text) : Action := fun s => do
  let (v,h) ← make s (.object 2) [field "message" (.primitive (.text message))]
  return (.thrown v,h)

def normal : Action := fun s => some (.normal (some .undef),s)

def callable : V → Bool
  | .object i => (decide (2 ≤ i ∧ i ≤ 22) && i % 2 == 0) ||
      decide (24 ≤ i ∧ i ≤ 27) || i == 30 || i == 33 || i == 34
  | _ => false

inductive Path where
  | localName (name : String)
  | foreignType
  deriving Lean.ToExpr

def resolve (strict : Bool) (h : World) : Path → Option V
  | .localName x => fetch strict x h
  | .foreignType => do property h (← fetch strict "realmGlobal" h) "TypeError"

theorem nativeConstructor : property initial (.object 15) "constructor" = some (.object 14) := by rfl
theorem foreignConstructor : property initial (.object 23) "constructor" = some (.object 22) := by rfl
theorem foreign_names :
    property initial (.object 14) "name" = property initial (.object 22) "name" ∧
    equal (.object 14) (.object 22) = false := ⟨rfl,rfl⟩
theorem fresh_binding (strict : Bool) :
    fetch strict "TypeError" (TryCatch.enter initial [("TypeError",.object 20)]) =
      some (.object 20) := by cases strict <;> rfl

end JsProof.Test262.HarnessSelf
