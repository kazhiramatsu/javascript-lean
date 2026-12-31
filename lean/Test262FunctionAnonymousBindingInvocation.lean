import Test262FunctionAnonymousBindingAllocation

/-! Run both invocations on the same heap. Successful string compilation is a host premise for the audited inputs. The extra eval gate applies only to the nested form and only to empty source. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionAnonymousBinding
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionBodyConversion (literal parameter all_arguments parameters)
open AsyncNamedScope (Environment descend named)

structure Gate where
  dynamic : Host
  direct : Text → Bool

def Permits (g : Gate) (s : Text) (c : Code) :=
  g.dynamic ⟨[],s⟩ = true ∧
    ∀ b, c = .closure b true → g.direct [] = true

def title (b : Bool) := if b then "anonymous" else ""

inductive Returns (gate : Gate) (e : Scope) (h : Store) :
    Code → Datum → Store → Prop where
  | direct : Returns gate e h .read (typeof (AsyncNamedScope.get (outer e))) h
  | closure : Fresh h (title b) self t →
      Returns gate e h (.closure b false)
        (typeof (AsyncNamedScope.get (inside (outer e) self b))) t
  | eval : Fresh h (title b) self t → gate.direct [] = true →
      Performs [] (inside (outer e) self b) .undef env →
      Returns gate e h (.closure b true) (typeof (AsyncNamedScope.get env)) t

def final (h : Store) : Code → Store
  | .read => h
  | .closure b _ => (FunctionNew.ordinary h (title b) 0).2

theorem returned {g : Gate} {e : Scope} (absent : AsyncNamedScope.get e.realm = none)
    (h : Store) {s c} (ok : Permits g s c) : Returns g e h c (observed c) (final h c) := by
  cases c with
  | read =>
    rw [← actual absent 0 .read]
    exact .direct
  | closure b d =>
    let i := (FunctionNew.ordinary h (title b) 0).1
    rw [← actual absent i (.closure b d)]
    cases d with
    | false => exact .closure (fresh h _)
    | true => exact .eval (fresh h _) (ok.2 b rfl) .empty

inductive Evaluates (g : Gate) (e : Scope) (h : Store) (s : Text) :
    Bool → Datum → Store → Prop where
  | invoke :
      (∀ t, Prepared argument toText t (build s).args (.ok ⟨[],s⟩,t)) →
      g.dynamic ⟨[],s⟩ = true → compile s = some c →
      Fresh h "anonymous" fn t → Returns g e t c result u →
      Evaluates g e h s c.nested result u

def endState (h : Store) (c : Code) := final (FunctionNew.ordinary h "anonymous" 0).2 c

theorem executed {g : Gate} {e : Scope} (absent : AsyncNamedScope.get e.realm = none)
    (h : Store) {s c} (ok : Permits g s c) (parse : compile s = some c) :
    Evaluates g e h s c.nested (observed c) (endState h c) :=
  .invoke (fun t => prepared t s) ok.1 parse (fresh h _) (returned absent _ ok)

end JsProof.Test262.FunctionAnonymousBinding
