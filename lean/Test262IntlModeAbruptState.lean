import Test262IntlInvalidOptionsRun
import Test262SymbolJournal

/-!
A fresh NumberFormat option object and a user method that throws an
instance of the local harness's Test262Error. Distinguish a lookup
failure from the method call and the exception created by the call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlModeAbrupt
open Values Objects


open GeneratorMeta (Store V key hidden fn link)
open IntlConstruction (ctor proto calls ops)
open IntlInvalidOptions.Scene (initialFor en lists strings)
open Objects.Intl.Constraint (Column)
open ArrayCallback.Dense (buffer)
open Objects.Intl.Options (ascii)

def mode := Column.roundingMode
def sym := Symbols.Constant.toPrimitive.id
def errorProto : Object := {prototype:=some 0,properties:=[hidden "constructor" (.object 14) true]}
def errorCtor := fn 1 "Test262Error" 1 [link 13 true]
def custom := ({prototype:=some 0} : Object).put Conversion.toStringKey (.fresh (.object 15))
def broken := Objects.Value.object 16

def base (x : V) : Store :=
  let h := initialFor .number errorProto
  let h := (h.allocate errorCtor).2
  let h := (h.allocate (fn 1 "toString" 0)).2
  let h := (h.allocate custom).2
  (h.allocate (mode.option.literalBag x)).2

def created (x : V) := ((base x).allocate (ConstructorRealm.instanceObject proto)).2
def stage (x : V) := ((created x).allocate (buffer (some 0) [en])).2
def testError := (ConstructorRealm.instanceObject 13).put (key "message") (.fresh (GeneratorMeta.str ""))
def cause (h : Store) : Outcome Unit V :=
  let entry := h.allocate testError
  (.throwValue (.object entry.1),entry.2)

def dispatch (h : Store) (f self : V) (args : List V) : Option (Outcome Unit V) :=
  if f = .object 15 ∧ self = broken ∧ args = [] then some (cause h) else none

def conversion : Strings.Ops Unit :=
  {strings with
   conversion := {get := fun h i k => Objects.get calls h i k (.object i) 2
                  callable := fun _ v => decide (v = .object 15)
                  call := dispatch}
   toPrimitive := sym}

structure Thrown : Prop where
  absent : Get calls (stage broken) 16 (.symbol sym) broken 2 (.normal .undef,stage broken)
  read : Get calls (stage broken) 16 Conversion.toStringKey broken 2 (.normal (.object 15),stage broken)
  called : dispatch (stage broken) (.object 15) broken [] = some (cause (stage broken))
  conversion : Strings.Coerced conversion (stage broken) broken .string conversion.codec.asText
    (.throwValue (.object 20),(cause (stage broken)).2)
  parent : IntlConstruction.access (stage broken) 14 (key "prototype") (.object 13)
  fresh : (stage broken).node 20 = none
  created : (cause (stage broken)).2.node 20 = some testError
  message : IntlConstruction.access (cause (stage broken)).2 20 (key "message") (GeneratorMeta.str "")
  caught : IntlConstruction.access (cause (stage broken)).2 20 (key "constructor") (.object 14)

theorem thrown : Thrown := by
  have absent : conversion.conversion.get (stage broken) 16 (.symbol sym) =
      some (.normal .undef,stage broken) := rfl
  have read : conversion.conversion.get (stage broken) 16 Conversion.toStringKey =
      some (.normal (.object 15),stage broken) := rfl
  have invoked : conversion.conversion.call (stage broken) (.object 15) broken [] =
      some (cause (stage broken)) := rfl
  refine ⟨get_iff.mpr absent,get_iff.mpr read,invoked,?_,get_iff.mpr rfl,rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩
  exact .thrown (.fallback absent rfl (.thrown (.called read rfl invoked)))

theorem newSymbol (p : Symbols.Pool) (ok : Symbols.Earlier p) (s : Text) :
    Symbols.find (.localId 0 (some s)) (Symbols.replay p [.create (some s)]) = some (Symbols.next p) ∧
    ∀ w : Symbols.Constant, w.id ≠ Symbols.next p :=
  ⟨(Symbols.creates_fresh ok [] (some s)).1,
    fun w => Symbols.fresh_distinct w _ (Nat.le_add_right _ _)⟩

theorem symbolic (i : SymbolId) : Strings.Coerced conversion (stage (.symbol i)) (.symbol i)
    .string conversion.codec.asText (.typeError,stage (.symbol i)) :=
  .value (x:=.symbol i) rfl rfl

end JsProof.Test262.IntlModeAbrupt
