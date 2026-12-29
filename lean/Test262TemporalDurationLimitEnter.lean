import Test262TemporalDurationLimitPairs

/-!
For compare, construct the other zero duration before either conversion.
If the failing argument is second, also finish the successful conversion
of the first argument. In a member call, resolve the inherited method and
perform the receiver brand check before converting the argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationLimit
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Fixture Live Ready Shared)
open TemporalDurationReject (Fields Argument Pristine Prepared Rejected)
open TemporalTypes (Available Literal Walk)

open TemporalConstruct (Input)
open TemporalInvalid (Op appropriate New BeforeString Enters MemberLookup)

inductive Use where
  | fromString
  | compare
  | arithmetic (input : Input) (subtract : Bool)
  deriving Lean.ToExpr

def Use.site : Use → Site
  | .fromString => ⟨.duration,.fromString⟩
  | .compare => ⟨.duration,.compare⟩
  | .arithmetic x sub => ⟨x.family,if sub then .subtract else .add⟩

def Use.binding : Use → Option Fixture
  | .arithmetic x _ => some ⟨"instance",x⟩
  | _ => none

def Use.supports : Use → Bool
  | .arithmetic x _ => decide (x.family ≠ .monthDay)
  | _ => true

def Use.calls : Use → List (Option Bool)
  | .compare => [some true,some false]
  | _ => [none]

def zero : Input := ⟨.duration,[]⟩

inductive Enter (r : Realm) (i : ObjectId) (v : V) (w : World S) :
    Use → Option Bool → World S → Prop where
  | fromString : Enter r i v w .fromString none w
  | compare {first a b t} : New r w zero a b → Ready r b .duration a →
      BeforeString r b a first t → Enter r i v w .compare (some first) t
  | arithmetic {x sub} : x.family ≠ Family.monthDay →
      MemberLookup r (Use.arithmetic x sub).site w i →
      Enters (Use.arithmetic x sub).site w i [v] →
      Enter r i v w (.arithmetic x sub) none w

structure Active (r : Realm) (fn i : ObjectId) (m : Use) (w : World S) : Prop where
  listed : m.site.target.Listed
  permits : m.supports = true
  live : Live r m.site w
  clean : Pristine r fn w
  ready : Shared r w m.site m.binding i
  prepared : TemporalInvalid.prepared m.site m.binding = true

variable {S : Type} {w t u : World S} {r : Realm} {fn i j : ObjectId}
  {arg : Source} {v : V} {row : Row} {ys : List Row}
variable {m : Use} {pos : Option Bool}

theorem Active.later (h : Active r fn i m w) (ext : w.extendsHeap t) : Active r fn i m t :=
  ⟨h.listed,h.permits,h.live.preserved ext,h.clean.preserved ext,
    h.ready.preserved ext,h.prepared⟩

theorem enter (v : V) (h : Active r fn i m w) (atPos : pos ∈ m.calls) :
    ∃ t, Enter r i v w m pos t ∧ w.extendsHeap t := by
  cases m with
  | fromString =>
    have eq : pos = none := List.mem_singleton.mp atPos
    cases eq
    exact ⟨_,.fromString,World.unchanged _⟩
  | compare =>
    have make (first : Bool) : ∃ t, Enter r i v w .compare (some first) t ∧ w.extendsHeap t := by
      obtain ⟨a,b,made,valid,ext⟩ := TemporalInvalid.new_value r w
        (show appropriate .duration zero = true by decide +kernel)
      obtain ⟨t,seen,more⟩ := TemporalInvalid.before first valid
      exact ⟨_,.compare made valid seen,World.append ext more⟩
    cases atPos with
    | head => exact make true
    | tail _ rest =>
      have eq := List.mem_singleton.mp rest
      cases eq
      exact make false
  | arithmetic x sub =>
    have eq : pos = none := List.mem_singleton.mp atPos
    cases eq
    have init : TemporalInvalid.initialized x.family (Use.arithmetic x sub).binding = true :=
      h.prepared
    have known := h.ready init
    have member : (Use.arithmetic x sub).site.op.proto = true := by cases sub <;> rfl
    exact ⟨_,.arithmetic (of_decide_eq_true h.permits) (known.method h.live member)
      (TemporalInvalid.enters known _),World.unchanged _⟩

end JsProof.Test262.TemporalDurationLimit
