import Test262AccessorBuiltinFormat

/-!
Ordinary GetV boxes the lookup base. The receiver in Invoke is still the original primitive or object. All admitted properties are data descriptors. The String wrapper uses its own length and its original prototype's toString for charAt coercion. Unavailable method bodies reject the input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AccessorBuiltin
open Values (Text)
open GeneratorMeta (V key ascii str num flag unpack repack)
open Objects (Object ObjectId Descriptor Key Outcome)
open Objects.Assign (lengthKey indexKey)
open ObjectBox (World State Brand put)
open Values (Number)

abbrev Operation := Objects.Invocation.Operations State
abbrev Reply := Outcome State V

def boolId := 22
def numberId := 23
def fixedId := 24
def stringId := 25
def charId := 26
def errorCtor := 27
def errorProto := 28

def methodAt (h : World) (brand : Brand) (name : String) (arity : Nat) : World :=
  let o := (h.node brand.prototype).getD {}
  let d := Descriptor.data (.object h.nodes.length) true false true
  ((h.setNode brand.prototype (o.put (key name) d)).allocate
    (ObjectBox.functionObject arity)).2

def realm : World :=
  let h := methodAt ObjectBox.initial .boolean "toString" 0
  let h := methodAt h .number "toString" 1
  let h := methodAt h .number "toFixed" 1
  let h := methodAt h .string "toString" 0
  let h := methodAt h .string "charAt" 1
  let ctor := (ObjectBox.functionObject 1).put (key "prototype") (.data (.object errorProto) false false false)
  let h := (h.allocate {ctor with prototype := some 30}).2
  let h := (h.allocate {prototype := some 29,properties :=
    [(key "constructor",.data (.object errorCtor) true false true)]}).2
  let h := (h.allocate {prototype := some Brand.ordinary.prototype,properties :=
    [(key "constructor",.data (.object 30) true false true)]}).2
  let h := (h.allocate ((ObjectBox.functionObject 1).put (key "prototype")
    (.data (.object 29) false false false))).2
  let h := put (put h "undefined" .undef) "TypeError" (.object errorCtor)
  put (put (put h "Boolean" (.object Brand.boolean.ctor)) "Number" (.object Brand.number.ctor))
    "String" (.object Brand.string.ctor)

def raw (h : World) : V → Option V
  | .object i => ObjectBox.wrapped h i
  | x => some x

def read (h : World) (i : ObjectId) (k : Key) (_ : V) : Option Reply := do
  pure (.normal (← ObjectBox.read h i k),h)

def stringBody (h : World) (method receiver : V) (args : List V) : Option Reply := do
  guard (method = .object stringId ∧ args = [])
  let .primitive (.text x) ← raw h receiver | none
  pure (.normal (.primitive (.text x)),h)

def strings : Objects.Strings.Ops State where
  codec := ⟨NumberText.render,fun _ => none,NumericText.toNumber⟩
  conversion := { Compound.conversion with
    callable := fun h v => v == .object stringId || Compound.conversion.callable h v
    call := stringBody }
  toPrimitive := Compound.arithmetic.symbol
  isRegExp _ _ := none

def character := Objects.Strings.Position.one .charAt

def charAt (h : World) (v : V) (args : List V) : Option Reply := do
  let t ← character.run strings h v args
  pure (t.result.map Objects.Value.primitive,t.heap)

def call (h : World) (id : ObjectId) (v : V) (args : List V) : Option Reply := do
  if id = charId then charAt h v args
  else if id = stringId then stringBody h (.object id) v args
  else if id = boolId then
    guard (args = [])
    let .primitive (.flag b) ← raw h v | none
    pure (.normal (str (if b then "true" else "false")),h)
  else
    let .primitive (.number n) ← raw h v | none
    let fixed := decide (id = fixedId)
    guard (fixed ∨ id = numberId)
    guard (args = if fixed then [num 5] else [])
    let out ← format n fixed
    pure (.normal (.primitive (.text out)),h)

def ops : Operation where
  realm := ObjectBox.realm
  get := read
  callable _ i := boolId ≤ i && i ≤ charId
  call := call

theorem accessed {h i k receiver v t} (ok : read h i k receiver = some (.normal v,t)) :
    t = h ∧ ObjectBox.read h i k = some v := by
  obtain ⟨x,found,eq⟩ := unpack ok
  cases eq
  exact ⟨rfl,found⟩

theorem supplied {h v k args result t}
    (ok : Objects.Invocation.Invoked ops h v k args (.normal result,t)) :
    ∃ base w id, Objects.Lineage.coerce ObjectBox.realm h v = some (.normal base,w) ∧
      ObjectBox.read w base k = some (.object id) ∧
      ops.callable w id = true ∧ call w id v args = some (.normal result,t) := by
  cases ok with
  | method found applied =>
    cases applied with
    | called callable invoked =>
      cases found with
      | property box lookup =>
        obtain ⟨rfl,read⟩ := accessed (receiver := v) lookup
        exact ⟨_,_,_,box,read,callable,invoked⟩

theorem string_conversions {h v args result t}
    (ok : charAt h v args = some (result,t)) :
    ∃ tr, Objects.Strings.Executes strings h (character.plan v args) tr ∧
      result = tr.result.map Objects.Value.primitive ∧ t = tr.heap := by
  obtain ⟨tr,ran,eq⟩ := unpack ok
  cases eq
  exact ⟨tr,Objects.Strings.run_iff.mp ran,rfl,rfl⟩

end JsProof.Test262.AccessorBuiltin
