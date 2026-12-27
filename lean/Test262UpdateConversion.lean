import Test262UpdateSyntax

/-!
Install Object.prototype.toString and Function.prototype.toString beside
the existing wrapper intrinsics. The result of the latter is consumed
only by StringToNumber. SourceText and NativeFunction representations
of an ordinary function both start with 'f'.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Update
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Update (Operation Direction Position Actions)
open ObjectBox (World State Brand lookup put)


def initial : World :=
  let base := ObjectBox.initial
  let (obj,middle) := base.allocate (ObjectBox.functionObject 0)
  let (fn,all) := middle.allocate (ObjectBox.functionObject 0)
  let tag := (ObjectBox.prototype .ordinary).put Conversion.toStringKey
    (.data (.object obj) true false true)
  let text := (ObjectBox.prototype .function).put Conversion.toStringKey
    (.data (.object fn) true false true)
  (all.setNode Brand.ordinary.prototype tag).setNode Brand.function.prototype text

def call (tail : Text) (h : World) (method receiver : V) (args : List V) :
    Option (Outcome State V) := do
  guard args.isEmpty
  let .object i := receiver | none
  let .object f := method | none
  if f == Brand.ordinary.method then return (.normal receiver,h)
  if f == 22 then
    guard ((← h.node i).prototype == some Brand.ordinary.prototype)
    return (.normal (str "[object Object]"),h)
  if f == 23 then
    guard (ObjectBox.functionResult h i).isSome
    return (.normal (.primitive (.text (102::tail))),h)
  Compound.valueOf h method receiver args

def conversion (tail : Text) : Conversion.Operations State where
  get h i k := do return (.normal (← ObjectBox.read h i k),h)
  callable h
    | .object i => ObjectBox.callable h i || i == 22 || i == 23
    | _ => false
  call := call tail

def numeric : V → Option (Objects.Completion V)
  | .primitive (.text (102::_)) => some (.normal (.primitive (.number .nan)))
  | v => Compound.numeric v

def arithmetic (tail : Text) : Objects.Compound.Arithmetic State :=
  { Compound.arithmetic with conversion := conversion tail, numeric }

def representative := GeneratorMeta.ascii "unction(){}"

theorem function_invalid (tail : Text) :
    NumericText.parse (102::tail) = none := by
  cases tail <;> rfl

theorem retain_first (s : Text) :
    (s ++ [102]).dropWhile NumericText.space = s.dropWhile NumericText.space ++ [102] := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,List.dropWhile_cons,List.dropWhile_cons]
    cases h : NumericText.space x
    · rfl
    · exact ih

theorem trim_first (tail : Text) :
    NumericText.trim (102::tail) =
      102::(tail.reverse.dropWhile NumericText.space).reverse := by
  change ((102::tail).reverse.dropWhile NumericText.space).reverse = _
  rw [List.reverse_cons,retain_first,List.reverse_append]
  rfl

theorem malformed_numeric (tail : Text) :
    NumericText.evaluate (NumericText.parse (NumericText.trim (102::tail))) = some .nan := by
  rw [trim_first,function_invalid]; rfl

theorem function_to_number (h : World) (tail : Text) :
    Objects.Compound.afterPrimitive (arithmetic tail) .sub h (.primitive (.text (102::tail))) =
      some (.normal (.primitive (.number .nan)),h) := rfl

theorem function_call {h : World} {i : ObjectId} {v : V}
    (function : ObjectBox.functionResult h i = some v) (tail : Text) :
    call tail h (.object 23) (.object i) [] = some (.normal (.primitive (.text (102::tail))),h) := by
  change ((guard (ObjectBox.functionResult h i).isSome : Option Unit).bind
    (fun _ => some (Completion.normal (Value.primitive (.text (102::tail))),h))) = _
  rw [function]
  rfl

theorem all_representations {h : World} {i : ObjectId} {v : V}
    (function : ObjectBox.functionResult h i = some v) (tail : Text) :
    Objects.Compound.chain (call tail h (.object 23) (.object i) [])
        (fun value t => Objects.Compound.afterPrimitive (arithmetic tail) .sub t value) =
      some (.normal (.primitive (.number .nan)),h) := by
  rw [function_call function]; rfl

def wrap (h : World) (b : Brand) (v : V) : Option (V × World) := do
  let .primitive d := v | none
  match b with
  | .number => ObjectBox.applyObject h .construct (.primitive (.number (← Compound.number d)))
  | .boolean => ObjectBox.applyObject h .construct (flag d.truth)
  | .string => ObjectBox.applyObject h .construct (.primitive (.text (← ObjectBox.text v)))
  | _ => none

def nest (h : World) (v : V) : List Container → Option (V × World)
  | [] => some (v,h)
  | c::cs => do
    let (v,t) ← nest h v cs
    match c with
    | .field x => return ObjectBox.literalObject t [(key x,v)]
    | .items leading => ObjectBox.literalArray t (leading ++ [v])
end JsProof.Test262.Update
