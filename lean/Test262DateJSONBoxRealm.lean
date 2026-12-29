import Test262DateJSONErrors
import Test262BoxedBrand
import Test262SymbolData

/-!
Number and Symbol wrappers extend the same Date realm. Both primitive
projections consult the actual internal data of the receiver. A property
placed on one prototype cannot provide the other prototype's brand.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateJSONBox
open Objects Objects.Dates DateJSONCall
open GeneratorMeta (V key)
open DateHintRealm (fn)
open Values (Datum Number)

def numberProto := ({prototype := some 7} : Object).put Conversion.valueOfKey
  (.data (.object 24) true false true)
def symbolProto := ({prototype := some 7} : Object).put (.symbol DateHintRealm.symbol)
  (.data (.object 25) false false true)
def constructor (f : Object) (i : ObjectId) :=
  f.put (key "prototype") (.data (.object i) false false false)
def initial : H :=
  let h := (DateJSONCall.world [numberProto,symbolProto,fn,fn,constructor fn 22,
      {prototype := some 7}]).heap
  h.setNode 10 (constructor DateHintRealm.symbols 23)

theorem constructors : IntrinsicOwn.Reads initial 26 (key "prototype") (.object 22) ∧
    IntrinsicOwn.Reads initial 10 (key "prototype") (.object 23) ∧
    IntrinsicOwn.Reads initial 22 Conversion.valueOfKey (.object 24) ∧
    IntrinsicOwn.Reads initial 23 (.symbol DateHintRealm.symbol) (.object 25) :=
  ⟨IntrinsicOwn.reads (o := constructor fn 22) rfl (Object.own_put _ _ _),
   IntrinsicOwn.reads (o := constructor DateHintRealm.symbols 23) rfl (Object.own_put _ _ _),
   IntrinsicOwn.reads (o := numberProto) rfl (Object.own_put _ _ _),
   IntrinsicOwn.reads (o := symbolProto) rfl (Object.own_put _ _ _)⟩

def symbol : SymbolId := (Symbols.reserve (.localId 0 none) []).1

theorem fresh : symbol ≠ DateHintRealm.symbol ∧ symbol ≠ 1 ∧
    Symbols.atId symbol (Symbols.reserve (.localId 0 none) []).2 = some (.localId 0 none) :=
  ⟨by decide,by decide,rfl⟩

def realm : Boxing.Realm State :=
  {box with wrapperPrototype := fun v => match v with
    | .primitive (.number _) => some 22
    | .symbol _ => some 23
    | _ => none}

def numbers (h : H) : BoxedBrand.Slots :=
  h.extra.wrappers.filterMap fun row => match row.2 with
    | .primitive d => some (row.1,d)
    | _ => none

def symbols (h : H) : SymbolPrototype.World :=
  ⟨h.nodes,h.extra.wrappers.filterMap fun row => match row.2 with
    | .symbol id => some (row.1,id)
    | _ => none⟩

def perform (h : H) (f self : V) (args : List V) : Option Out :=
  if f = .object 24 then some (BoxedBrand.invoke .numberValue (numbers h) self args,h)
  else if f = .object 25 then some (SymbolPrototype.call [] (symbols h) .toPrimitive self args,h)
  else DateJSONCall.invoke h f self args

def hooks : ToJSON.Ops State :=
  ⟨realm,⟨fun h i k => DateJSONCall.read h i k (.object i),
    fun h f => decide (f = .object 24 ∨ f = .object 25) || callable h f,perform⟩,
    DateHintRealm.symbol⟩

def remember (h : H) (i : ObjectId) (v : V) : H :=
  {h with extra := realm.remember h.extra i v}

theorem number_value (h : H) (i : ObjectId) (x : Number) (args : List V) :
    let t := remember h i (.primitive (.number x))
    BoxedBrand.ThisValue .number (numbers t) (.object i) (.number x) ∧
    perform t (.object 24) (.object i) args = some (.normal (.primitive (.number x)),t) := by
  intro t
  have hit : BoxedBrand.slot (numbers t) i = some (.number x) := by
    change BoxedBrand.slot ((i,.number x) :: numbers h) i = _
    rw [BoxedBrand.slot,List.find?_cons]
    dsimp only
    have same : (i == i) = true := Nat.beq_refl i
    rw [same]
    rfl
  have valid : BoxedBrand.ThisValue BoxedBrand.Method.numberValue.family
      (numbers t) (.object i) (.number x) := .boxed hit rfl
  exact ⟨valid,congrArg (fun c => some (c,t)) (BoxedBrand.branded valid args)⟩

theorem symbol_value (h : H) (i : ObjectId) (id : SymbolId) (args : List V) :
    let t := remember h i (.symbol id)
    SymbolPrototype.ThisSymbolValue (symbols t) (.object i) id ∧
    perform t (.object 25) (.object i) args = some (.normal (.symbol id),t) := by
  intro t
  have hit : SymbolPrototype.slot (symbols t) i = some id := by
    change (((i,id) :: (symbols h).extra).find? (fun p => p.1 == i)).map Prod.snd = _
    rw [List.find?_cons]
    dsimp only
    have same : (i == i) = true := Nat.beq_refl i
    rw [same]
    rfl
  have valid : SymbolPrototype.ThisSymbolValue (symbols t) (.object i) id := .boxed hit
  exact ⟨valid,congrArg (fun c => some (c,t)) (SymbolPrototype.call_ok valid .toPrimitive [] args)⟩

def wrapper (p : ObjectId) : Object := {prototype := some p}

theorem number_box (h : H) (x : Number) :
    ToJSON.Boxed hooks h (.primitive (.number x))
      (.normal h.nodes.length,remember (h.allocate (wrapper 22)).2 h.nodes.length
        (.primitive (.number x))) := ToJSON.toObject_iff.mp rfl

theorem symbol_box (h : H) (id : SymbolId) :
    ToJSON.Boxed hooks h (.symbol id)
      (.normal h.nodes.length,remember (h.allocate (wrapper 23)).2 h.nodes.length (.symbol id)) :=
  ToJSON.toObject_iff.mp rfl

end JsProof.Test262.DateJSONBox
