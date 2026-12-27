import Test262LegacyAccessorsSyntax

/-!
The four methods are extra non-enumerable data properties of the realm's
Object prototype. Global var declarations create fresh own properties,
including declarations with names inherited from that prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.LegacyAccessors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Legacy (Method Side)
open ObjectLineage (globalId objectParent functionParent)
open ObjectBox (Brand)

inductive Event where
  | callback (id : ObjectId) (receiver : V) (args : List V)
  | action (m : Method) (receiver key arg : V) (result : Objects.Completion V)
  | same (a b : V)
  | caught (testError : Bool)
  | verified (id : ObjectId) (key : Key)
  deriving Repr, Lean.ToExpr

structure State where
  bodies : List (ObjectId × Function) := []
  links : List (ObjectId × ObjectId × ObjectId) := []
  nextSymbol : Nat := 1
  invalid : Bool := false
  events : List Event := []
  deriving Repr, Lean.ToExpr

abbrev World := Heap State
abbrev Response := Outcome State V

def methodId : Method → ObjectId
  | .define .getter => 48
  | .define .setter => 49
  | .lookup .getter => 50
  | .lookup .setter => 51

def testPrototype : ObjectId := 52
def testConstructor : ObjectId := 53

def asMethod (id : ObjectId) := methods.find? (fun m => methodId m == id)

def methodObject (m : Method) : Object :=
  (ObjectBox.functionObject m.arity).put (key "name") (.data (str m.name) false false true)

def install (o : Object) (m : Method) : Object :=
  o.put (key m.name) (.data (.object (methodId m)) true false true)

def ordinary : Object := {prototype := objectParent}

def initial : World :=
  let builtins := ObjectLineage.initial.nodes
  let proto := methods.foldl install (builtins.headD ordinary)
  let test := ordinary.put (key "constructor") (.data (.object testConstructor) true false true)
  let ctor := (ObjectBox.functionObject 1).put (key "prototype")
    (.data (.object testPrototype) true false false)
  ⟨[proto] ++ builtins.tail ++ methods.map methodObject ++ [test,ctor],{}⟩

def realm : Boxing.Realm State :=
  ⟨Brand.ordinary.prototype,ObjectBox.realm.wrapperPrototype,fun s _ _ => s⟩

def bindingValue (h : World) (x : String) : Option V := do
  let o ← h.node globalId
  let some (.data v true true false) := o.own (key x) | none
  return v

def reserve (h : World) (x : String) : Option World := do
  let o ← h.node globalId
  guard (binding x && o.extensible && (o.own (key x)).isNone)
  return h.setNode globalId (o.put (key x) (.data .undef true true false))

def assign (h : World) (x : String) (v : V) : Option World := do
  let o ← h.node globalId
  let some (.data _ true true false) := o.own (key x) | none
  return h.setNode globalId (o.put (key x) (.data v true true false))

def record (h : World) (event : Event) : World :=
  {h with extra := {h.extra with events := event::h.extra.events}}

def body (h : World) (id : ObjectId) : Option Function :=
  (h.extra.bodies.find? (fun p => p.1 == id)).map Prod.snd

def callable (h : World) (id : ObjectId) :=
  (body h id).isSome || (asMethod id).isSome

def link (h : World) (id : ObjectId) : Proxies.Link :=
  match h.extra.links.find? (fun p => p.1 == id) with
  | some (_,target,handler) => .live target handler
  | none => .ordinary

def ordinaryPath (h : World) (i : ObjectId) : Nat → Bool
  | 0 => false
  | n+1 => match link h i,h.node i with
    | .ordinary,some o =>
      match o.prototype with
      | none => true
      | some j => ordinaryPath h j n
    | _,_ => false

def allocate (h : World) (o : Object) : V × World :=
  (.object h.nodes.length,(h.allocate o).2)

def closure (h : World) (fn : Function) : V × World :=
  let i := h.nodes.length
  let f := (ObjectBox.functionObject 0).put (key "prototype")
    (.data (.object (i+1)) true false false)
  let prototype := ordinary.put (key "constructor") (.data (.object i) true false true)
  let t := ((h.allocate f).2.allocate prototype).2
  (.object i,{t with extra := {h.extra with bodies := (i,fn)::h.extra.bodies}})

def makeProxy (h : World) (target handler : ObjectId) : V × World :=
  let id := h.nodes.length
  let t := (h.allocate {}).2
  (.object id,{t with extra := {t.extra with links := (id,target,handler)::t.extra.links}})

def testError : Object :=
  ({prototype := some testPrototype} : Object).put (key "message") (.fresh (str ""))

def typeof (h : World) : V → V
  | .object i => str (if callable h i then "function" else "object")
  | v => ObjectBox.typeof ObjectBox.initial v

def executeBody (h : World) : Function → Option Response
  | .noop => some (.normal .undef,h)
  | .thrower => some (.throwValue (.object h.nodes.length),(h.allocate testError).2)
  | .increment x => do
    let old ← bindingValue h x
    let new ← ObjectBox.plus old (num 1)
    let t ← assign h x new
    return (.normal .undef,t)

def invoke (id : ObjectId) (receiver : V) (args : List V) (h : World) : Option Response := do
  let fn ← body h id
  executeBody (record h (.callback id receiver args)) fn

def unsupported (h : World) : Outcome State α :=
  (.throwValue .undef,{h with extra := {h.extra with invalid := true}})

def call (id : ObjectId) (receiver : V) (args : List V) (h : World) : Response :=
  (invoke id receiver args h).getD (unsupported h)

def attrs : Objects.Properties.Hooks State := ⟨call,callable⟩
end JsProof.Test262.LegacyAccessors
