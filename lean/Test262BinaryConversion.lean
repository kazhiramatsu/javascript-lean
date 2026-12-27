import Test262BinaryBody

/-!
An ordinary conversion follows the same heap as the source expression.
Each method invocation records the target, receiver and arguments before
executing the body. The only native string tag handled here belongs to
ordinary objects with no observable @@toStringTag.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)

def ordinaryTag (h : World) (i : ObjectId) : Run := do
  let receiver ← h.node i
  guard (receiver.prototype == some ObjectBox.Brand.ordinary.prototype)
  guard (!(callable h i) && (ObjectBox.wrapped (project h) i).isNone)
  return (.normal (str "[object Object]"),h)

def sourceText (h : World) (i : ObjectId) : Run := do
  let c ← findBody h i
  let src ← c.source
  return (.normal (.primitive (.text src)),h)

theorem retained (body : findBody h i = some c) (text : c.source = some src) :
    sourceText h i = some (.normal (.primitive (.text src)),h) := by
  rw [sourceText,body]
  dsimp only [Option.bind,Bind.bind]
  rw [text]
  rfl

theorem unavailable (body : findBody h i = some c) (text : c.source = none) :
    sourceText h i = none := by
  rw [sourceText,body]
  dsimp only [Option.bind,Bind.bind]
  rw [text]

def builtinCall (h : World) (id : ObjectId) (receiver : V) (args : List V) : Run := do
  guard args.isEmpty
  let .object i := receiver | none
  if id == ObjectBox.Brand.ordinary.method then return (.normal receiver,h)
  if id == stringId then return ← ordinaryTag h i
  if id == functionStringId then return ← sourceText h i
  let (result,t) ← Compound.valueOf (project h) (.object id) receiver []
  return (result,restore h t)

def execute (h : World) (id : ObjectId) (receiver : V) (args : List V) : Run :=
  let t := record h id receiver args
  match findBody h id with
  | some c => c.run receiver t
  | none => builtinCall t id receiver args

def conversion : Conversion.Operations State where
  get h i k := do return (.normal (← ObjectBox.read (project h) i k),h)
  callable h | .object i => callable h i
             | _ => false
  call h | .object i => execute h i
         | _ => fun _ _ => none

def arithmetic : Objects.Compound.Arithmetic State :=
  {conversion, symbol := Compound.arithmetic.symbol, numeric := Compound.numeric,
   compute := Compound.compute}

theorem executes (body : findBody h i = some c) (receiver : V) (args : List V) :
    execute h i receiver args = c.run receiver (record h i receiver args) := by
  rw [execute]
  dsimp only
  rw [body]

theorem user_throw (body : findBody h i = some ⟨true,.value v,none,src⟩) :
    execute h i r args = some (.throwValue v,record h i r args) :=
  executes body r args

theorem user_identity (body : findBody h i = some ⟨false,.receiver,none,src⟩) :
    execute h i r args = some (.normal r,record h i r args) :=
  executes body r args

theorem valueOf_self (h : World) (i : ObjectId) :
    builtinCall h ObjectBox.Brand.ordinary.method (.object i) [] =
      some (.normal (.object i),h) := rfl

theorem fresh_result (h : World) (self : V) :
    (Closure.run ⟨false,.emptyObject,none,none⟩ self h).map Prod.fst = some (.normal (.object h.nodes.length)) := rfl

theorem opaque_wrapper {h : World} {id : ObjectId} {receiver : V} {out : Outcome State V}
    (notSelf : (id == ObjectBox.Brand.ordinary.method) = false)
    (notString : (id == stringId) = false)
    (notFunction : (id == functionStringId) = false)
    (ok : builtinCall h id receiver [] = some out) :
    ∃ i v b, receiver = .object i ∧ ObjectBox.wrapped (project h) i = some v ∧
      ObjectBox.wrapperType v = some b ∧ id = b.method ∧ out = (.normal v,h) := by
  cases receiver with
  | object i =>
    change (if id == ObjectBox.Brand.ordinary.method then _ else
      if id == stringId then _ else if id == functionStringId then _ else
        (do let (r,t) ← Compound.valueOf (project h) (.object id) (.object i) []
            return (r,restore h t))) = _ at ok
    rw [notSelf,notString,notFunction] at ok
    cases val : Compound.valueOf (project h) (.object id) (.object i) [] with
    | none => rw [val] at ok; cases ok
    | some result =>
      obtain ⟨j,v,b,_,self,wrapped,brand,m,done⟩ := Compound.checked_receiver val
      cases self
      cases m
      rw [val] at ok
      subst result
      cases ok
      exact ⟨_,v,b,rfl,wrapped,brand,rfl,rfl⟩
  | _ => cases ok

end JsProof.Test262.BinaryScript
