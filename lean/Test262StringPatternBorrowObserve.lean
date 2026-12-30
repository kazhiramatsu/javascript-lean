import Test262StringPatternBorrowCall
import Test262StringPatternValues

/-! Read the match result from the actual result object. A String(x)
expectation uses a separate lookup and conversion, with a round-trip
certificate for a Number receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringPatternBorrow
open Objects
open Values (Text Datum Number)
open StringScripts (World operations)
open StringPatternValues (Field Read read read_ok)

def project (h : World) (v : Objects.Value) : Option Field → Option Objects.Value
  | none => some v
  | some k => do
    let .object i := v | none
    read h i (k.key 0)

inductive Projected (h : World) : Objects.Value → Option Field → Objects.Value → Prop where
  | raw : Projected h v none v
  | field : Read h i (k.key 0) y → Projected h (.object i) (some k) y

theorem projected (ok : project h v k = some y) : Projected h v k y := by
  cases k with
  | none => cases ok;exact .raw
  | some =>
    cases v with
    | object => exact .field (read_ok ok)
    | _ => cases ok

inductive Expected where
  | constant (d : Datum)
  | rendered
  deriving Lean.ToExpr

def expect (f : Frame) (h : World) : Expected → Option Objects.Value
  | .constant d => some (.primitive d)
  | .rendered => do
    guard (StringPattern.stringBinding.check h)
    let .primitive (.number n) := f.receiver | none
    return .primitive (.text (← NumberText.render n))

inductive ExpectedValue (f : Frame) (h : World) : Expected → Objects.Value → Prop where
  | constant : ExpectedValue f h (.constant d) (.primitive d)
  | rendered : StringPattern.stringBinding.Read h → f.receiver = .primitive (.number n) →
      NumberText.render n = some s → NumericText.toNumber s = some (NumberText.canonical n) →
      ExpectedValue f h .rendered (.primitive (.text s))

theorem expected (ok : expect f h e = some z) : ExpectedValue f h e z := by
  cases e with
  | constant => cases ok;exact .constant
  | rendered =>
    rw [expect] at ok
    obtain ⟨_,found,tail⟩ := Assign.bind_some_iff.mp ok
    split at tail
    next n eq =>
      obtain ⟨s,cast,done⟩ := Assign.bind_some_iff.mp tail
      cases done
      exact .rendered (RegExpMatch.Lookup.read (GeneratorMeta.guarded found)) eq cast
        (NumberText.roundtrip cast)
    next => cases tail

structure Row where
  args : Arguments
  field : Option Field
  want : Expected
  deriving Lean.ToExpr

def step (f : Frame) (m : Method) (h : World) (r : Row) : Option World := do
  let u ← select f m h
  let (v,t) ← invoke f u m r.args
  let y ← project t v r.field
  let z ← expect f t r.want
  guard (ArraySearch.equal .indexOf y z)
  return t

def Step (f : Frame) (m : Method) (h : World) (r : Row) (t : World) :=
  ∃ u v y z, Selected f m h u ∧ Invoked f u m r.args v t ∧ Projected t v r.field y ∧
    ExpectedValue f t r.want z ∧ ArraySearch.equal .indexOf y z = true

theorem stepped (ok : step f m h r = some t) : Step f m h r t := by
  obtain ⟨_,sel,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,u⟩,called,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,left,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,right,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,pass,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨_,_,_,_,selected sel,invoked called,projected left,expected right,GeneratorMeta.guarded pass⟩

end JsProof.Test262.StringPatternBorrow
