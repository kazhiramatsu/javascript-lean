import ObjectStringConversion
import ObjectIntlOptions

/-!
ECMA-402 §20.1.1. RequireObjectCoercible runs before either ToString. The receiver converts before the argument. Only then can Construct(%Intl.Collator%, ...) run. Missing that, locales and options are normalized at their own positions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Compare
open Values (Text Number)
variable {S A : Type}
abbrev Next (S A : Type) := Text → Text → Value → Value → Heap S → Option (Outcome S A)

def run (ops : Strings.Ops S) (h : Heap S) (self : Value) (args : List Value)
    (next : Next S A) :=
  if Strings.nullish self then some (.typeError,h) else
    Outcome.after (Strings.toText ops h self) fun a t =>
      Outcome.after (Strings.toText ops t (args.headD .undef)) fun b u =>
        next a b (args.tail.headD .undef) (args.tail.tail.headD .undef) u

variable {ops : Strings.Ops S} {h t u : Heap S} {self : Value} {args : List Value}

theorem nullish (bad : Strings.nullish self = true) (args) (next : Next S A) :
    run ops h self args next = some (.typeError,h) := by rw [run,ite_eq_left bad]

theorem omitted (ops : Strings.Ops S) (h self) (next : Next S A) :
    run ops h self [] next = run ops h self [.undef] next := rfl

theorem left_throw {e} (live : Strings.nullish self = false)
    (hit : Strings.toText ops h self = some (.throwValue e,t)) (args) (next : Next S A) :
    run ops h self args next = some (.throwValue e,t) := by rw [run,live,hit];rfl

theorem right_throw {a e} (live : Strings.nullish self = false)
    (first : Strings.toText ops h self = some (.normal a,t))
    (hit : Strings.toText ops t (args.headD .undef) = some (.throwValue e,u))
    (next : Next S A) : run ops h self args next = some (.throwValue e,u) := by
  rw [run,live,first];change Outcome.after (Strings.toText ops t (args.headD .undef)) _ = _
  rw [hit];rfl

theorem converted {a b} (live : Strings.nullish self = false)
    (first : Strings.toText ops h self = some (.normal a,t))
    (second : Strings.toText ops t (args.headD .undef) = some (.normal b,u))
    (next : Next S A) :
    run ops h self args next = next a b (args.tail.headD .undef) (args.tail.tail.headD .undef) u := by
  rw [run,live,first]
  change Outcome.after (Strings.toText ops t (args.headD .undef)) _ = _
  rw [second];rfl

abbrev Comparator := Text → Text → Number
def resolved (cmp : Comparator) : Next S Number := fun a b _ _ h => some (.normal (cmp a b),h)

def text (s : Text) := Value.primitive (.text s)
def undefined := Options.ascii "undefined"

theorem asText {s : Text} (fits : Strings.allowed s = true) (ops : Strings.Ops S) (h) :
    Strings.toText ops h (text s) = some (.normal s,h) := by
  have out : ops.codec.asText (text s) = some (.normal s) := by
    change (if Strings.allowed s then some (Completion.normal s) else none) = _
    rw [ite_eq_left fits]
  exact Strings.coerce_iff.mpr (.value (x:=text s) rfl out)

def Same (ops : Strings.Ops S) (h : Heap S) (s : Text) :=
  ∀ (A : Type) (next : Next S A),
    run ops h (text s) [] next = next s undefined .undef .undef h ∧
    run ops h (text s) [.undef] next = next s undefined .undef .undef h ∧
    run ops h (text s) [text undefined] next = next s undefined .undef .undef h

theorem same {s : Text} (fits : Strings.allowed s = true) (ops : Strings.Ops S) (h) : Same ops h s := by
  have left := asText fits ops h
  have right : Strings.toText ops h .undef = some (.normal undefined,h) := rfl
  have defined := asText (s:=undefined) rfl ops h
  intro A next
  exact ⟨converted (args:=[]) rfl left right next,converted (args:=[.undef]) rfl left right next,
    converted (args:=[text undefined]) rfl left defined next⟩

end JsProof.Objects.Intl.Compare
