import ObjectDateInstant
import ObjectDateEnglishHost
import ObjectDateCallNow
import Test262DateExpr
import Test262MathExactCompute

/-! A clock observation includes the native UTC rendering. The validated
English scanner independently checks that each value represents the
reading rounded down to a whole second. The native Date.parse policy
and the timing condition between consecutive samples are separate. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 22000
namespace JsProof.Test262.DateClockPair
open Objects.Dates
open Values (Text Number)

def seconds (r : CallNow.Reading) := r.milliseconds / 1000
def stamp (r : CallNow.Reading) := seconds r * 1000

structure Sample (host : English.Host) where
  now : CallNow.Reading
  text : Text
  rendered : Display.render .full (host.name now.milliseconds) (.finite now.milliseconds) =
    some text
  decoded : English.decode text = some (stamp now)

theorem Sample.valid (a : Sample host) : (Epoch.finite (stamp a.now)).Valid := by
  obtain ⟨f,_,range,eq⟩ := English.parse_iff.mp a.decoded
  rw [← eq]
  exact range.2.2.2

theorem Sample.native (a : Sample host) (law : English.Agrees host) :
    host.native a.text = Number.ofInt (stamp a.now) :=
  law _ _ _ _ (.inl rfl) a.now.valid a.rendered a.decoded

def Window (x y : CallNow.Reading) :=
  seconds x = seconds y ∨ seconds x = seconds y + 1 ∨ seconds x + 1 = seconds y

theorem upper {x y : Int} (ok : x ≤ y + 1000) : x / 1000 ≤ y / 1000 + 1 := by
  rw [← Int.add_mul_ediv_right y 1 (by decide : (1000 : Int) ≠ 0),Int.one_mul]
  exact Int.ediv_le_ediv (by decide) ok

theorem within {x y : CallNow.Reading}
    (a : x.milliseconds ≤ y.milliseconds + 1000)
    (b : y.milliseconds ≤ x.milliseconds + 1000) : Window x y := by
  rcases Int.le_add_one_iff.mp (upper a) with le|eq
  · rcases Int.le_add_one_iff.mp (upper b) with ge|eq
    · exact .inl (Int.le_antisymm le ge)
    · exact .inr (.inr eq.symm)
  · exact .inr (.inl eq)

def accepts (n : Int) : Option Bool := do
  let abs ← MathExact.compute [.ofInt n] (.special .abs)
  return abs.le (.ofInt 1000)

theorem window {x y} (bound : Window x y) :
    accepts (stamp x - stamp y) = some true ∧ exact (stamp x - stamp y) = true := by
  rw [stamp,stamp,← Int.sub_mul]
  rcases bound with eq|eq|eq
  · rw [eq,Int.sub_self]
    exact ⟨rfl,rfl⟩
  · rw [eq,Int.add_comm _ 1,Int.add_sub_cancel]
    exact ⟨rfl,rfl⟩
  · rw [← eq,← Int.sub_sub,Int.sub_self]
    exact ⟨rfl,rfl⟩

def difference (x y : Int) : DateExpr.Expr :=
  ⟨.literal x,[(.sub,.literal y)]⟩

theorem bounded {n : Int} (valid : (Epoch.finite n).Valid) : exact n = true := by
  have limits : -limit ≤ n ∧ n ≤ limit := valid
  exact decide_eq_true ⟨Int.le_trans (by decide) limits.1,Int.le_trans limits.2 (by decide)⟩

theorem literal {n : Int} (ok : exact n = true) :
    DateExpr.Ref.eval [] (.literal n) = some n := by
  rw [DateExpr.Ref.eval,ite_eq_left ok]

structure Arithmetic (x y : Number) (a b : Int) (accepted : Bool) : Prop where
  left : Instant.big x = some a
  right : Instant.big y = some b
  subtract : DateExpr.Evaluated [] (difference a b) (a - b)
  magnitude : ∃ v, MathExact.Computes [.ofInt (a-b)] (.special .abs) v ∧
    v.le (.ofInt 1000) = accepted
  unique : accepts (a-b) = some accepted

theorem arithmetic {host : English.Host} (law : English.Agrees host) (x y : Sample host)
    {q} (ok : accepts (stamp x.now - stamp y.now) = some q)
    (safe : exact (stamp x.now - stamp y.now) = true) :
    Arithmetic (host.native x.text) (host.native y.text) (stamp x.now) (stamp y.now) q := by
  rw [x.native law,y.native law]
  refine ⟨(Instant.converted x.valid).1,(Instant.converted y.valid).1,
    ⟨_,literal (bounded x.valid),.step (literal (bounded y.valid)) safe .done⟩,?_,ok⟩
  obtain ⟨v,ran,hit⟩ := Objects.Assign.bind_some_iff.mp ok
  exact ⟨v,MathExact.computed ran,Option.some.inj hit⟩

end JsProof.Test262.DateClockPair
