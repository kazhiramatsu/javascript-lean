import Test262StringMutationEffects

/-! A successful declaration extends the scope only after its
initializer. A custom key must be outside the fixed own and inherited
keys of an ordinary string wrapper, including Annex B accessors. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMutation.Parser
open Objects
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open StringCreation.Parser (datum text)

inductive SortOfName where
  | alias | wrapper | primitive
  deriving DecidableEq

abbrev Scope := List (String × SortOfName)

def kind (env : Scope) (name : String) :=
  (env.find? (fun e => e.1 == name)).map Prod.snd

def fresh (env : Scope) (name : String) :=
  Realm.scriptIdentifier name && (kind env name).isNone &&
    !["assert","undefined","arguments","eval"].contains name

def custom : Text → Bool
  | 95 :: 95 :: c :: tail =>
    !["__proto__","__defineGetter__","__defineSetter__","__lookupGetter__","__lookupSetter__"].any
      (fun prop => decide (Assignments.ascii prop = 95 :: 95 :: c :: tail))
  | _ => false

theorem reserved :
    custom (Assignments.ascii "__proto__") = false ∧
    custom (Assignments.ascii "__lookupSetter__") = false ∧
    custom (Assignments.ascii "trim") = false := ⟨rfl,rfl,rfl⟩

def parent : Reader Source
  | .word "String" :: .dot :: .word "prototype" :: rest => some (.prototype,rest)
  | .word "Object" :: .dot :: .word "prototype" :: rest => some (.objectPrototype,rest)
  | _ => none

def receiver (env : Scope) : Reader Source
  | .word "String" :: .dot :: .word "prototype" :: rest => some (.prototype,rest)
  | .word name :: rest => do
    guard (kind env name = some .wrapper)
    return (.localName name,rest)
  | _ => none

def inherits (env : Scope) : Reader (Source × Source) := fun ts => do
  let (ancestor,.dot :: .word "isPrototypeOf" :: .lp :: xs) ← parent ts | none
  let (subject,.rp :: rest) ← receiver env xs | none
  return ((ancestor,subject),rest)

def expected (env : Scope) : Reader Expected := fun ts => do
  if let .word name :: tail := ts then
    if kind env name = some .primitive then return (.name name,tail)
  let (s,rest) ← text ts
  return (.text s,rest)

def declaration (env : Scope) (name : String) : Reader (SortOfName × Action)
  | .word "String" :: .dot :: .word "prototype" :: .dot :: .word "constructor" ::
      .semi :: tail => some ((.alias,.alias name),tail)
  | .word "new" :: .word ref :: .lp :: tail => do
    let ctor ← if ref = "String" then pure Source.string else do
      guard (kind env ref = some .alias)
      pure (.localName ref)
    let (d,.rp :: .semi :: rest) ← datum tail | none
    return ((.wrapper,.construct name ctor d),rest)
  | ts => do
    let (s,.semi :: rest) ← text ts | none
    return ((.primitive,.literal name s),rest)

def update (env : Scope) : Reader Action := fun ts => do
  let (r,.dot :: .word name :: .gt :: xs) ← receiver env ts | none
  if name = "toString" then
    let .word "Object" :: .dot :: .word "prototype" :: .dot :: .word "toString" ::
      .semi :: tail := xs | none
    return (.write r Conversion.toStringKey .toString,tail)
  let k := Assignments.ascii name
  guard (custom k)
  let (s,.semi :: tail) ← text xs | none
  return (.write r (.string k) (.literal s),tail)

def query (env : Scope) : Reader Query
  | .dot :: .word "constructor" :: .equal true true :: .word "String" :: tail =>
    some (.constructorIsString,tail)
  | .dot :: .word "toString" :: .lp :: .rp :: .equal strict negate :: tail => do
    let (e,rest) ← expected env tail
    return (.stringCall strict negate e,rest)
  | .lb :: .text k :: .rb :: .equal true true :: tail => do
    guard (custom k)
    let (d,rest) ← datum tail
    return (.property (.string k) d,rest)
  | .equal strict negate :: tail => do
    let (s,rest) ← text tail
    return (.compareText strict negate s,rest)
  | _ => none

def test (env : Scope) : Reader Action
  | .bang :: .lp :: xs => do
    let ((ancestor,instanceSource),.rp :: rest) ← inherits env xs | none
    return (.test instanceSource (.parent ancestor),rest)
  | ts => do
    let (r,tail) ← receiver env ts
    let (q,rest) ← query env tail
    return (.test r q,rest)

end JsProof.Test262.StringMutation.Parser
