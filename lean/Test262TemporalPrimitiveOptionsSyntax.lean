import Test262TemporalTypes
import Test262TemporalInfinityLex
import ObjectTemporalRenderISO

/-!
Separate references to pre-existing operands from fresh object
literal evaluation. A string initializer must parse under the requested
Temporal goal before its bound receiver can be used.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrimitiveOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open TemporalTypes (TypeErrorInfo Global Clean Bag Stored Sample Attempt Context Available Walk)
open TemporalInvalid (Site New)
open TemporalTypes (wrong parameter)

inductive Source where
  | construct (name : String) (input : Input)
  | fromText (name : String) (family : Family) (src : Text)
  deriving Lean.ToExpr

def Source.name : Source → String
  | .construct s _ | .fromText s .. => s

def Source.valid (f : Family) : Source → Bool
  | .construct _ input => TemporalInvalid.appropriate f input
  | .fromText _ g t =>
    decide (f = g ∧ (g = .yearMonth ∨ g = .time)) && (ISO.convert f t).isSome

inductive Plan where
  | single (receiver : Source) (leading : TemporalTypes.Form)
  | pair (left right : Source) (swapped : Bool)
  | fields (xs : Bag)
  | hours (n : Int)
  | mixed (xs : Bag) (str : Text) (input : Input)
  deriving Lean.ToExpr

inductive Operand where
  | expression (form : TemporalTypes.Form)
  | other (id : ObjectId)
  | bag (xs : Bag) (id : ObjectId)
  | hours (n : Int)
  | formatted (str : Text)
  | existing (id : ObjectId)

def Plan.valid (s : Site) : Plan → Bool
  | .single r form => s.op.proto && r.valid s.family &&
    TemporalTypes.Attempt.ok s ⟨form,.type⟩
  | .pair l r _ => TemporalTypes.difference s.op && l.valid s.family && r.valid s.family
  | .fields xs =>
    decide (s.op = .fromString ∧ s.family = .monthDay) &&
    TemporalTypes.represents xs false s.family &&
    decide (TemporalTypes.scan xs (TemporalTypes.order false s.family) = some .proceed)
  | .hours n => decide (s.op = .fromString ∧ s.family = .time) && Literal.safe (.integer n)
  | .mixed xs str input =>
    decide (s.op = .fromString ∧ s.family = .yearMonth) &&
    TemporalTypes.represents xs false s.family &&
    decide (TemporalTypes.scan xs (TemporalTypes.order false s.family) = some .proceed) &&
    (ISO.convert s.family str).isSome && TemporalInvalid.appropriate s.family input

structure Program where
  site : Site
  plan : Plan
  samples : List Sample
  valuesFirst : Bool
  callback : Bool
  deriving Lean.ToExpr

def check (p : Program) :=
  p.site.target.admitted && p.plan.valid p.site &&
    decide (0 < p.samples.length ∧ p.samples.length ≤ Arrays.maxLength) &&
    p.samples.all (TemporalTypes.excluded (parameter p.site))

def Operand.vector : Operand → List V
  | .other i | .existing i | .bag _ i => [.object i]
  | .formatted str => [text str]
  | _ => []

variable {S : Type} {r : Realm} {e : TypeErrorInfo} {w t u : World S} {f : Family}
  {i j a : ObjectId} {b : Bag} {p : Program} {s : Site} {x : V} {l : List V}
  {z : Text} {o : Option ISO.Reading} {src : Source} {q : Plan} {d : Operand}

inductive Made (strict : Bool) (r : Realm) (f : Family) (w : World S) :
    Source → ObjectId → World S → Prop where
  | ctor {id input k m} : New r w input k m → TemporalBuiltin.Bound strict id k →
      Made strict r f w (.construct id input) k m
  | parsed {id g str k m result} : f = g → (g = .yearMonth ∨ g = .time) →
      ISO.Parsed f str result → w.create r.prototype result.payload = some (k,m) →
      w.Created r.prototype result.payload k m → TemporalBuiltin.Bound strict id k →
      Made strict r f w (.fromText id g str) k m

theorem make (strict : Bool) (r : Realm) (w : World S) (ok : src.valid f = true) :
    ∃ i t, Made strict r f w src i t ∧ Ready r t f i ∧ w.extendsHeap t := by
  cases src with
  | construct id input =>
    obtain ⟨i,t,alloc,ready,pres⟩ := TemporalInvalid.new_value r w (x := input) (f := f) ok
    exact ⟨i,t,.ctor alloc (TemporalBuiltin.bound _ _ _),ready,pres⟩
  | fromText id g str =>
    obtain ⟨left,yes⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨tag,plain⟩ := of_decide_eq_true left
    cases found : ISO.convert f str with
    | none => rw [found] at yes; cases yes
    | some result =>
      have parsed := ISO.parsed found
      obtain ⟨i,t,alloc,h⟩ := World.created w r.prototype parsed.valid
      refine ⟨i,t,.parsed tag plain parsed alloc h (TemporalBuiltin.bound _ _ _),
        ⟨_,h.2.2.2.1,parsed.brand,parsed.valid,?_⟩,h.2.2.2.2.2.2⟩
      rw [← parsed.brand]
      exact h.2.2.1

end JsProof.Test262.TemporalPrimitiveOptions
