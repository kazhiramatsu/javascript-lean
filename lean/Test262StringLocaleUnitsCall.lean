import ObjectStringCollationScale
import Test262StringLocaleEquivalenceSequence

/-! Actual argument lists are kept distinct through method lookup.
Only after the first argument is selected and ToString runs are
omission, undefined and its spelling identified. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringLocaleUnits
open Objects
open Values (Text Number)
open StringLocaleEquivalence (initial literal Listed listed site to_text)
open Strings.Collation (Collator)
open Strings.Collation.Scale
open StringCalls (ops)

def spelling := GeneratorMeta.ascii "undefined"

def Call (stream : Stream) (i : Nat) (x : Text) (args : List Objects.Value)
    (y : Text) (answer : Number) : Prop :=
  StringMethodLoan.Resolved site initial (literal x) initial ∧
    Strings.Collation.Operands ops initial (literal x) (args.head?.getD .undef)
      x y initial initial ∧
    Strings.Collation.run (stream i) ops initial (literal x) (args.head?.getD .undef) =
      some (.ok answer,initial)

theorem ordinary {x y : Text} {args : List Objects.Value}
    (left : Strings.allowed x = true)
    (right : Strings.Coerced ops initial (args.head?.getD .undef) .string
      ops.codec.asText (.normal y,initial)) (stream : Stream) (i : Nat) :
    Call stream i x args y ((stream i).compare x y) := by
  have both : Strings.Collation.Operands ops initial (literal x) (args.head?.getD .undef)
      x y initial initial := ⟨rfl,to_text left,right⟩
  exact ⟨StringMethodLoan.resolved rfl,both,both.executes (stream i)⟩

theorem call {x y : Text} {args : List Objects.Value}
    (left : Strings.allowed x = true)
    (right : Strings.Coerced ops initial (args.head?.getD .undef) .string
      ops.codec.asText (.normal y,initial)) (h : At stream i x y s) :
    Call stream i x args y (unit s) := h ▸ ordinary left right stream i

theorem absent : Strings.Coerced ops initial .undef .string ops.codec.asText
    (.normal spelling,initial) := Strings.coerce_iff.mp rfl

def Stable (stream : Stream) (i : Nat) (x : Text) :=
  ∃ s, At stream i x spelling s ∧ At stream (i+1) x spelling s ∧
    At stream (i+2) x spelling s ∧ At stream (i+3) x spelling s

def Row (stream : Stream) (i : Nat) (x : Text) :=
  ∃ a b c d,
    Call stream i x [] spelling a ∧ Call stream (i+1) x [.undef] spelling b ∧
    a.strictEqual b = true ∧ Call stream (i+2) x [.undef] spelling c ∧
    Call stream (i+3) x [literal spelling] spelling d ∧ c.strictEqual d = true

theorem row {stream : Stream} {x : Text}
    (left : Strings.allowed x = true) (host : Stable stream i x) : Row stream i x := by
  obtain ⟨s,a,b,c,d⟩ := host
  exact ⟨unit s,unit s,unit s,unit s,call left absent a,call left absent b,
    same s,call left absent c,call left (to_text rfl) d,same s⟩

def Paired (stream : Stream) (x y : Text) :=
  ∃ s, At stream 0 x y s ∧ At stream 1 y x (opposite s)

def Reverse (stream : Stream) (x y : Text) :=
  ∃ a b, Call stream 0 x [literal y] y a ∧ Call stream 1 y [literal x] x b ∧
    a.strictEqual b.negate = true

theorem reverse {stream : Stream} {x y : Text}
    (left : Strings.allowed x = true) (right : Strings.allowed y = true)
    (host : Paired stream x y) : Reverse stream x y := by
  obtain ⟨s,a,b⟩ := host
  exact ⟨unit s,unit (opposite s),call left (to_text right) a,
    call right (to_text left) b,reversed s⟩

theorem scaledOpposite {c : Collator} {x y : Text}
    (left : Strings.allowed x = true) (right : Strings.allowed y = true)
    (a : c.compare x y = unit .lt) (b : c.compare y x = unit .gt) :
    let stream := fun _ : Nat => scaled c
    ∃ u v, Call stream 0 x [literal y] y u ∧ Call stream 1 y [literal x] x v ∧
      u.strictEqual v.negate = false :=
  ⟨(scaled c).compare x y,(scaled c).compare y x,
    ordinary (args := [literal y]) left (to_text right) (fun _ => scaled c) 0,
    ordinary (args := [literal x]) right (to_text left) (fun _ => scaled c) 1,
    (magnitude_matters a b).1⟩

theorem scaledSecond {c : Collator} {x : Text} (left : Strings.allowed x = true)
    (b : c.compare x spelling = unit .gt) :
    let stream := fun i : Nat => if i = 0 then c else scaled c
    ∃ u v, Call stream 0 x [] spelling u ∧ Call stream 1 x [.undef] spelling v ∧
      u.strictEqual v = false := by
  intro stream
  refine ⟨c.compare x spelling,(scaled c).compare x spelling,
    ordinary (args := []) left absent stream 0,
    ordinary (args := [.undef]) left absent stream 1,?_⟩
  change (c.compare x spelling).strictEqual (stretch (c.compare x spelling)) = false
  rw [b]
  rfl

end JsProof.Test262.StringLocaleUnits
