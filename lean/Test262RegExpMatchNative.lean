import ObjectRegExpConstruct
import Test262RegExpMatchRealm

/-! A closed constructor family for the matchAll reader. Patterns are
drawn from direct literal spellings or the ordinary conversion of an
empty ordinary receiver. No engine-specific RegExp.source is consulted. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatch
open Objects
open Values (Text)
open StringScripts (World)
open StringMatchIterator (ctor)

inductive Pattern where
  | dot
  | word
  | digit
  | phrase (s : Text)
  deriving Lean.ToExpr, DecidableEq

def Pattern.source : Pattern → Text
  | .dot => [46]
  | .word => [92,119]
  | .digit => [92,100]
  | .phrase s => s

def simpleUnit (c : Nat) :=
  c == 32 || c == 95 || (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)

def simple (s : Text) := !s.isEmpty && s.all simpleUnit

def Pattern.parse : String → Option Pattern
  | "/./" => some .dot
  | "/\\w/" => some .word
  | "/\\d/" => some .digit
  | name => do
    let 47 :: tail := Assignments.ascii name | none
    let 47 :: rev := tail.reverse | none
    guard (simple rev.reverse)
    return .phrase rev.reverse

def supported (source flags : Text) :=
  decide (flags = [] ∨ flags = [103] ∨ flags = [117]) &&
  decide (source = [] ∨ source = Pattern.dot.source ∨ source = Pattern.word.source ∨
    source = Pattern.digit.source ∨ simple source = true ∨
    source = Assignments.ascii "[object Object]")

def Pattern.valid : Pattern → Bool
  | .phrase s => simple s
  | _ => true

theorem recognized (p : Pattern) (valid : p.valid = true) (f : Text) (yes : f = [] ∨ f = [103] ∨ f = [117]) :
    supported p.source f = true := by
  rw [supported,decide_eq_true yes]
  rw [Bool.true_and,decide_eq_true_eq]
  cases p with
  | dot => exact .inr (.inl rfl)
  | word => exact .inr (.inr (.inl rfl))
  | digit => exact .inr (.inr (.inr (.inl rfl)))
  | phrase s => exact .inr (.inr (.inr (.inr (.inl valid))))

def original (base : ObjectId) (pattern : Option Pattern) (i : ObjectId) : Option Text :=
  if i = base then pattern.map Pattern.source else none

def nativeOps (scope : StringFlags.Scope) (base : ObjectId) (pattern : Option Pattern) :
    RegExpConstructor.Ops StringScripts.State :=
  ⟨(StringFlags.ops scope).strings,ctor,StringFlags.prototype,
   StringMatchIterator.native scope,StringScripts.getter,3,original base pattern,supported⟩

def native (scope : StringFlags.Scope) (p : Option Pattern) : Construct :=
  fun h c i flags => if c = ctor then RegExpConstructor.run (nativeOps scope i p) h i flags else none

theorem native_iff :
    native scope p h c i flags = some out ↔
      c = ctor ∧ RegExpConstructor.Built (nativeOps scope i p) h i flags out := by
  rw [native]
  split
  next yes => rw [and_iff_right yes];exact RegExpConstructor.run_iff
  next no =>
    constructor
    · intro eq;cases eq
    · intro eq;exact False.elim (no eq.1)

theorem internal (scope : StringFlags.Scope) (i : ObjectId) (p : Pattern) (isRx : Bool) (h : World) :
    RegExpConstructor.Selected (nativeOps scope i (some p)) i isRx h
      (.normal (.primitive (.text p.source)),h) := by
  apply RegExpConstructor.branded _ isRx h
  simp only [nativeOps,original,ite_true,Option.map]

theorem isregexp_error
    (error : RegExpFlags.Accessed (StringFlags.getter scope) StringFlags.accessor 3
      h i StringScripts.matchKey (.throwValue e,t))
    (p : Option Pattern) (flags : Text) :
    native scope p h ctor i flags = some (.throwValue e,t) :=
  native_iff.mpr ⟨rfl,RegExpConstructor.queried (StringFlags.match_throw error) _⟩

end JsProof.Test262.RegExpMatch
