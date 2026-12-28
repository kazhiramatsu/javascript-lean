import Test262TemporalOptions
import Test262TemporalText
import Test262TemporalInfinityLex
import ObjectTemporalRoundApply

/-!
Read the two shorthand properties of a round or difference call.
Every omitted option, including the increment, is also looked up
through the original object's prototype chain.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.TemporalRound
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open TemporalOptions (Clean Visible fieldKey)
open TemporalConstruct (Input Literal)
open Rounding (Mode)
open GeneratorMeta (V key ascii unpack guarded)
open Values (Text)

variable {S : Type} {w v z : World S} {r : Realm} {i j : ObjectId} {f : Family}
  {m : Mode} {u : Objects.Temporal.Options.Measure} {strict : Bool}
open Objects.Temporal.Options (Measure Kind Field Step Lookup)

structure Args where
  unit : Text
  mode : Text
  largest : Option Text
  deriving Repr, Lean.ToExpr

def Args.lookup (a : Args) : Lookup
  | .roundingMode => some a.mode
  | .smallestUnit => some a.unit
  | .largestUnit => a.largest
  | _ => none

def Args.bag (a : Args) (r : Realm) : Object :=
  let o : Object := {prototype := some r.objectProto}
  let o := match a.largest with
    | some x => o.put (fieldKey .largestUnit) (TemporalOptions.data x)
    | none => o
  (o.put (fieldKey .smallestUnit) (TemporalOptions.data a.unit)).put
    (fieldKey .roundingMode) (TemporalOptions.data a.mode)

theorem Args.own (a : Args) (r : Realm) (k : Field) :
    (a.bag r).own (fieldKey k) = (a.lookup k).map TemporalOptions.data := by
  by_cases h : k = .roundingMode
  · subst k; rw [bag,Object.own_put]; rfl
  rw [bag,Object.own_put_other _ (TemporalOptions.separate h)]
  by_cases eq : k = .smallestUnit
  · subst k; rw [Object.own_put]; rfl
  rw [Object.own_put_other _ (TemporalOptions.separate eq)]
  cases has : a.largest with
  | none =>
    cases k <;> first | rfl | contradiction | exact congrArg (Option.map TemporalOptions.data) has.symm
  | some value =>
    by_cases z : k = .largestUnit
    · subst k
      rw [Object.own_put]
      exact congrArg (Option.map TemporalOptions.data) has.symm
    rw [Object.own_put_other _ (TemporalOptions.separate z)]
    cases k <;> first | rfl | contradiction

theorem Args.parent (a : Args) (r : Realm) : (a.bag r).prototype = some r.objectProto := by
  unfold bag
  cases a.largest <;> rfl

theorem Args.visible (a : Args) (clean : Clean r w) (node : w.heap.node j = some (a.bag r))
    (k : Field) : Visible w j a.lookup k := by
  intro calls
  have own := a.own r k
  cases e : a.lookup k with
  | some s =>
    rw [e] at own
    exact ⟨_,Search.own node own,Objects.Read.data⟩
  | none =>
    rw [e] at own
    obtain ⟨o,proto,root,clear⟩ := clean
    exact ⟨_,Search.parent node own (a.parent r) (Search.missing proto (clear k) root),Objects.Read.absent⟩

def Args.accepts (a : Args) (kind : Options.Kind) (family : Family) : Bool :=
  match Options.readOrder kind family with
  | some steps => steps.all (fun k => decide (k.check kind a.lookup = .next))
  | none => false

inductive Reads (w : World S) (j : ObjectId) (a : Args) (kind : Options.Kind) :
    List Step → List Field → Prop where
  | nil : Reads w j a kind [] []
  | next {s tail ks} : TemporalOptions.Access w j a.lookup s →
      s.check kind a.lookup = .next → Reads w j a kind tail ks →
      Reads w j a kind (s::tail) (TemporalOptions.logRead s ks)

theorem reads {a : Args} {kind : Options.Kind} {steps : List Step}
    (seen : ∀ k, Visible w j a.lookup k)
    (ok : steps.all (fun s => decide (s.check kind a.lookup = .next)) = true) :
    Reads w j a kind steps (Options.untilError kind a.lookup steps) := by
  induction steps with
  | nil => exact .nil
  | cons s ss ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [TemporalOptions.until_cons,ite_eq_left ok.1]
    exact .next (TemporalOptions.access seen s) ok.1 (ih ok.2)

theorem accepted {a : Args} {kind : Options.Kind}
    (seen : ∀ k, Visible w j a.lookup k) (ok : a.accepts kind f = true) :
    ∃ steps, Options.readOrder kind f = some steps ∧
      Reads w j a kind steps (Options.untilError kind a.lookup steps) := by
  unfold Args.accepts at ok
  cases hit : Options.readOrder kind f <;> rw [hit] at ok
  · cases ok
  · exact ⟨_,rfl,reads seen ok⟩

end JsProof.Test262.TemporalRound
