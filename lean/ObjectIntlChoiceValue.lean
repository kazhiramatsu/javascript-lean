import ObjectIntlOptionRange

/-!
String-valued option inputs. The object literal has an ordinary,
writable toString data property. The call returns its captured string
only with the literal as receiver and with no arguments. A projection
of the fresh realm keeps the selected option, its value and method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Choice
open Values (Text)

inductive Input where
  | missing
  | string (v : Text)
  | method (v : Text)
  deriving Repr, Lean.ToExpr, DecidableEq

def textValue (v : Text) := Value.primitive (.text v)
def Input.value : Input → Value
  | .missing => .undef
  | .string t => textValue t
  | .method _ => .object 1

def Input.text : Input → Option Text
  | .missing => none
  | .string t | .method t => some t

abbrev Store := Heap Unit
def object : Object :=
  {prototype:=some 0,properties:=[(Conversion.toStringKey,.fresh (.object 2))]}

def realm (x : Getter) (v : Input) : Store :=
  ⟨[{},object,{},x.literalBag v.value],()⟩

def convertOps (v : Input) : Conversion.Operations Unit where
  get h i k := get Coercion.reject h i k (.object i) 2
  callable _ fn := decide (fn = .object 2)
  call h fn self args :=
    match v,fn,self,args with
    | .method t,.object 2,.object 1,[] => some (.normal (textValue t),h)
    | _,_,_,_ => none

def ops (id : SymbolId) (v : Input) : Strings.Ops Unit :=
  ⟨Range.codec,convertOps v,id,fun _ _ => none⟩

theorem primitive (x : Getter) (id : SymbolId) (v : Input) (t : Text) (ok : v.text = some t) :
    Conversion.Exotic.run (convertOps v) id (realm x v) (some .string) v.value =
      some (.normal (textValue t),realm x v) := by
  cases v with
  | missing => cases ok
  | string s | method s => cases ok; rfl

theorem coerced (x : Getter) (id : SymbolId) (v : Input) (t : Text)
    (ok : v.text = some t) (valid : Strings.allowed t = true) :
    Strings.Coerced (ops id v) (realm x v) v.value .string Range.codec.asText
      (.normal t,realm x v) := by
  refine .value (x:=textValue t) (Conversion.Exotic.run_iff.mp (primitive x id v t ok)) ?_
  change (do let u ← some t; if Strings.allowed u then some (Completion.normal u) else none) = _
  dsimp only [Bind.bind,Option.bind]
  rw [valid]
  rfl

end JsProof.Objects.Intl.Options.Choice
