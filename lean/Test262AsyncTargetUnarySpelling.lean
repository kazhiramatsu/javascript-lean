import Test262CallTargetFrame
import Test262DynamicUnaryRead
import Test262NumericText
import ObjectStringConversion

/-!
Unary plus on a constructor reaches OrdinaryToPrimitive with number hint. The Object.prototype.valueOf result is the function itself. Its string spelling does not form a StringNumericLiteral. The proof takes any size with the required grammar prefix, without relying on the conventional numeric literal length limit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncTargetUnary
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open FunctionNew (ordinary deny)
open TopLevel (varProperty)
open AsyncActivation (Receiver bindThis)
open FunctionDispatch (Request)
open JsProof.Values (Text Number Datum)
open DynamicUnary (Operator)

/-- Project the first non-space unit of a source-preserving function
expression or a NativeFunction. Whitespace and leading comments do not
have to be rendered identically. Include HTML and hashbang markers as
a conservative superset. -/
def Spelling (s : Text) := ∃ rest,
  NumericText.trim s = 102::rest ∨ NumericText.trim s = 47::rest ∨
  NumericText.trim s = 60::rest ∨ NumericText.trim s = 45::45::rest ∨
  NumericText.trim s = 35::rest

theorem source (body : Text) : Spelling ((102::body) ++ [125]) := by
  let s := (102::body) ++ [125]
  have fst : s.dropWhile NumericText.space = s := by rfl
  have last : s.reverse.dropWhile NumericText.space = s.reverse := by
    unfold s
    rw [List.reverse_append]
    rfl
  refine ⟨body ++ [125],.inl ?_⟩
  change NumericText.trim s = s
  rw [NumericText.trim,fst,last,List.reverse_reverse]

theorem invalid (spell : Spelling s) : NumericText.parse (NumericText.trim s) = none := by
  obtain ⟨xs,a|a|a|a|a⟩ := spell <;> rw [a] <;> rfl

def parseNumber (s : Text) :=
  NumericText.evaluate (NumericText.parse (NumericText.trim s))

theorem not_numeric (spell : Spelling s) : parseNumber s = some .nan := by
  rw [parseNumber,invalid spell]
  rfl

def proto := ({} : Object).put Conversion.valueOfKey (.data (.object 2) true false true)
def fnProto := (GeneratorMeta.fn 0 "" 0).put Conversion.toStringKey (.data (.object 3) true false true)
def root : CallTarget.Store := ⟨[proto,fnProto,GeneratorMeta.fn 1 "valueOf" 0,
    GeneratorMeta.fn 1 "toString" 0],()⟩
def created := (ordinary root "" 0).2
def entered := (created.allocate (FunctionNew.Base.fresh 0 (.object 4))).2
def fn := Objects.Value.object 5

def conversion (s : Text) : Conversion.Operations Unit where
  get h i k := Objects.get deny h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object 2 ∨ v = .object 3 ∨ v = fn)
  call h f recv args := do
    guard (recv = fn ∧ args = [])
    match f with
    | .object 2 => pure (.normal recv,h)
    | .object 3 => pure (.normal (.primitive (.text s)),h)
    | _ => none

def ops (s : Text) : Strings.Ops Unit :=
  ⟨⟨fun _ => none,fun _ => none,parseNumber⟩,conversion s,0,fun _ _ => none⟩

def ObservedNumber (s : Text) :=
  let h := entered
  Get deny h 5 (.symbol 0) fn 7 (.normal .undef,h) ∧
  Get deny h 5 Conversion.valueOfKey fn 7 (.normal (.object 2),h) ∧
  (conversion s).call h (.object 2) fn [] = some (.normal fn,h) ∧
  Get deny h 5 Conversion.toStringKey fn 7 (.normal (.object 3),h) ∧
  (conversion s).call h (.object 3) fn [] = some (.normal (.primitive (.text s)),h) ∧
  Strings.Coerced (ops s) h fn .number (ops s).codec.asNumber (.normal .nan,h) ∧
  Strings.toNumber (ops s) h fn = some (.normal .nan,h)

theorem converted (spell : Spelling s) : ObservedNumber s := by
  have step : (ops s).codec.asNumber (.primitive (.text s)) = some (.normal .nan) := by
    change (parseNumber s).map Objects.Completion.normal = _
    rw [not_numeric spell];rfl
  have coerced : Strings.Coerced (ops s) entered fn .number (ops s).codec.asNumber
      (.normal .nan,entered) :=
    .value (Conversion.Exotic.run_iff.mp rfl) step
  exact ⟨get_iff.mpr rfl,get_iff.mpr rfl,rfl,get_iff.mpr rfl,rfl,coerced,
    Strings.coerce_iff.mpr coerced⟩

end JsProof.Test262.AsyncTargetUnary
