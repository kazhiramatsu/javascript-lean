import Test262ClassFieldKeysRead

/-!
Symbol 11 is the realm's @@toPrimitive key, matching CompoundAccess.
Fresh symbols are disjoint from the reserved range. The conversion
callbacks either throw the harness error or return the immutable string
or symbol captured from this closed source.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.ClassDefinition (Field Pending Captured Filled)
open ClassProcess (Site Runner)
open Classes.Fields (Scalar)

def initial : World :=
  let h := SuperErrors.initial
  {h with extra := {h.extra with symbols := 32}}

def symbol (h : World) (x : String) : World :=
  let (v,t) := ObjectBox.freshSymbol h
  put t x v

theorem symbol_fresh (h : World) (x : String) (enough : 11 < h.extra.symbols)
    (same : (x == x) = true) :
    ObjectBox.lookup (symbol h x) x = some (.symbol h.extra.symbols) ∧
    (symbol h x).extra.symbols = h.extra.symbols + 1 ∧ h.extra.symbols ≠ 11 := by
  refine ⟨?_,rfl,Nat.ne_of_gt enough⟩
  unfold symbol ObjectBox.freshSymbol put ObjectBox.lookup
  simp only [List.find?_cons,same]
  rfl

theorem object_symbols :
    let h := symbol (symbol (symbol initial "s1") "s2") "s3"
    ObjectBox.lookup h "s1" = some (.symbol 32) ∧
    ObjectBox.lookup h "s2" = some (.symbol 33) ∧
    ObjectBox.lookup h "s3" = some (.symbol 34) ∧ h.extra.symbols = 35 :=
  ⟨rfl,rfl,rfl,rfl⟩

def Label.read (h : World) : Label → Option V
  | .text s => some (.primitive (.text s))
  | .ref x => ObjectBox.lookup h x

def Label.resolve (h : World) (name : Label) : Option Key := do
  match ← name.read h with
  | .primitive (.text s) => return .string s
  | .symbol id => return .symbol id
  | _ => none

def makeFunction (h : World) : FunctionBody → Option (V × World)
  | .skip => some (.undef,h)
  | .fail => do return (← ObjectBox.lookup h "err",h)
  | .yieldKey k => do
    let v ← k.read h
    match v with
    | .primitive (.text _) | .symbol _ => return ObjectBox.generated h v
    | _ => none

def makeExotic (h : World) : Option FunctionBody → Option (List (Key × V) × World)
  | none => some ([],h)
  | some f => do
    let (v,t) ← makeFunction h f
    return ([(.symbol 11,v)],t)

def Methods.bind (m : Methods) (h : World) (x : String) : Option World := do
  let (ext,t) ← makeExotic h m.exotic
  let (showKey,u) ← makeFunction t m.toString
  let (value,w) ← makeFunction u m.valueOf
  let (obj,z) := ObjectBox.literalObject w (ext ++ [(key "toString",showKey),(key "valueOf",value)])
  return put z x obj

def Setup.run : Setup → Option World
  | .log fresh => do
    let (arr,h) ← ObjectBox.literalArray initial []
    let t := put h "x" arr
    return if fresh then symbol t "y" else t
  | .convert fresh a b c => do
    let h := if fresh then symbol (symbol (symbol initial "s1") "s2") "s3" else initial
    let (err,t) := ObjectBox.generated h .undef
    let u ← a.bind (put t "err" err) "obj1"
    let w ← b.bind u "obj2"
    c.bind w "obj3"

def call (h : World) (fn self : V) (args : List V) : Option (Outcome State V) := do
  let .object i := fn | none
  let .object _ := self | none
  guard (args.isEmpty || decide (args = [Conversion.Exotic.argument (some .string)]))
  let err ← ObjectBox.lookup h "err"
  if fn = err then CompoundAccess.raiseError .harness h
  else return (.normal (← ObjectBox.functionResult h i),h)

def operations : Conversion.Operations State where
  get h i k := do return (.normal (← ObjectBox.read h i k),h)
  callable h | .object i => ObjectBox.callable h i
             | _ => false
  call := call

def names (h : World) : Expression → Option (Outcome State V)
  | .key k => do return (.normal (← k.read h),h)
  | _ => none

def init (h : World) (_ : ObjectId) : Expression → Option (Outcome State V)
  | .natural n => some (.normal (.primitive (.number (.ofNat n))),h)
  | .push entry result => do
    let t ← ObjectBox.push h "x" (.primitive (.text entry))
    return (.normal (.primitive (.text result)),t)
  | _ => none

def runner : Runner Expression := ⟨CompoundAccess.hooks operations,names,init⟩
end JsProof.Test262.ClassFieldKeys
