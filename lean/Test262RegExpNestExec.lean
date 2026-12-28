import Test262RegExpNestBuild

/-! Ordinary exec on the newly constructed matcher. There is no
global or sticky flag, so commit allocates an array without a write
to the RegExp object. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNest
open Objects
open Values (Text)
open Objects.RegExpNest (captures rule result selection fields Observed)
open RegExpSteps (ops)
open RegExpContext (Invoked)

def actual (s : Text) (n : Nat) := RegExpCore.array ops.arrayPrototype s n (result s n)
def answer := world.nodes.length
def afterExec (s : Text) (n : Nat) := (world.allocate (actual s n)).2

structure Executed (s : Text) (g : Bool) (n : Nat) : Prop where
  invocation : Invoked (rule s g n) rx .exec (.text s) world
    (.normal (some answer),afterExec s (captures g n))
  allocated : world.node answer = none ∧
    (afterExec s (captures g n)).node answer = some (actual s (captures g n))
  unchanged : (afterExec s (captures g n)).node rx = some StringFlags.literal
  values : Observed s (captures g n + 1) (actual s (captures g n))

theorem executed (ok : Valid s n) (g : Bool) : Executed s g n := by
  have fresh := (constructed ok g).instanceAt
  have allowed : RegExpCore.supported (rule s g n).header s = true := by
    have sizes : s.length ≤ ArraySearch.limit ∧ captures g n < Arrays.maxLength :=
      ⟨(Strings.allowed_iff.mp ok.text).2,ok.slots g⟩
    change (decide (s.length ≤ ArraySearch.limit ∧ captures g n < Arrays.maxLength) &&
      (true || _)) = true
    rw [decide_eq_true sizes];rfl
  refine ⟨⟨initialized.2.2.2.1,s,world,
    Strings.coerce_iff.mp (Strings.MatchCreation.primitive ok.text ops.strings world),trivial,
    allowed,.normal (a := .primitive (.number .posZero)) (t := world) ?_ ?_⟩,
    ⟨world.allocate_fresh (actual s (captures g n)),world.node_allocate _⟩,
    Heap.allocate_preserves fresh _,fields s (ok.slots g) _⟩
  · exact ⟨_,.own fresh (d := .data (.primitive (.number .posZero)) true false false) rfl,.data⟩
  · exact .normal (Strings.coerce_iff.mp (show Strings.toNumber ops.strings world
      (.primitive (.number .posZero)) = some (.normal .posZero,world) from rfl))
      ⟨_,selection s g n _,(RegExpCore.materialize_iff (ok.slots g)).mp rfl⟩

theorem roots (s : Text) (n : Nat) : Roots (afterExec s n) :=
  (initialized.1.grow StringFlags.literal).grow _

end JsProof.Test262.RegExpNest
