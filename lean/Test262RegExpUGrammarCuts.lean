import Test262RegExpUGrammar

/-! Every proposed transition is checked against the complete old
and new realm. No compression assumption is needed in the semantics. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 28000
namespace JsProof.Test262.RegExpUGrammar
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World)
open StringFlags (Realm)
open RegExpRawUnits (initial Ticket)
open RegExpPointReference (Row)
open RegExpDynamicChecks (checks Extends Expected)
open RegExpEarlyEscape (rejects Rejected rejected)

def join (xs ys : Program) := xs ++ ys
def passed (x : Ticket) (ys : Program) := (walk x.restore ys).isSome
def part (x : Ticket) (ys : Program) := walk x.restore ys

theorem append_walk (a b : Program) {r t : Realm} (first : walk r a = some t) :
    walk r (a ++ b) = walk t b := by
  induction a generalizing r with
  | nil => cases first;rfl
  | cons q qs ih =>
    obtain ⟨u,one,others⟩ := Assign.bind_some_iff.mp first
    rw [List.cons_append,walk,one]
    exact ih others

theorem merge (a b : Program) (x y : Ticket)
    (first : part x a = y.result) (rest : passed y b = true) :
    passed x (a ++ b) = true := by
  unfold passed
  rw [append_walk a b (t := y.restore) first]
  exact rest

theorem end_ok (x : Ticket) : passed x [] = true := rfl

theorem begin_ok (p : Program) (ok : passed RegExpRawUnits.root p = true) : check p = true := ok

end JsProof.Test262.RegExpUGrammar
