import Test262FunctionNameMethodReading

/-! The computed owner and selected descriptor channel are independent
of the expected string. Only the nine supported keys occur as methods. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameMethod
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameProperty (Name methods symbols Spells)
open FunctionMetadata (Role Label Resolved)
open Objects.RegExpDisplay (Original Render)

structure Query where
  item : Name
  wanted : Text
  deriving Lean.ToExpr, Repr

structure Prefixes where
  getter : Text
  setter : Text
  deriving Lean.ToExpr, Repr

def expected (marks : Prefixes) (p : Plan) (q : Query) : Text :=
  match p.mode with
  | .getter => marks.getter ++ q.wanted
  | .setter => marks.setter ++ q.wanted
  | _ => q.wanted

def ResultAt (r : Render) (p : Plan) (k : Name) :=
  let h := captured r p k
  Address r p ∧ (k.label r).resolve symbols = some (k.resolved r) ∧
  FunctionStorage.Captured (heap r p) 0 (k.keyAt r) 12 h ∧
  Get FunctionSurface.call h 12 p.mode.field (.object 12) 1 (.normal (.object k.id),h) ∧
  Get FunctionSurface.call h k.id (key "name") (.object k.id) 1
    (.normal (.primitive (.text (p.name r k))),h)

theorem listed (k : Name) (supported : k ≠ .point) : k ∈ methods := by
  cases k <;> repeat first | exact List.Mem.head _ | apply List.Mem.tail
  exact False.elim (supported rfl)

theorem resultAt (r : Render) (p : Plan) (supported : k ≠ Name.point) : ResultAt r p k :=
  ⟨selected ..,FunctionNameProperty.resolves ..,snapshot _ _ (listed _ supported),lookup ..,observed ..⟩

def isRight (r : Render) (marks : Prefixes) (p : Plan) (q : Query) :=
  decide (q.item ≠ Name.point) && decide (p.name r q.item = expected marks p q)

def Observed (r : Render) (marks : Prefixes) (p : Plan) (q : Query) :=
  ResultAt r p q.item ∧ p.name r q.item = expected marks p q

theorem answered {p q m r} (ok : isRight r m p q = true) : Observed r m p q := by
  obtain ⟨support,matchName⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨resultAt _ _ (of_decide_eq_true support),of_decide_eq_true matchName⟩

end JsProof.Test262.FunctionNameMethod
