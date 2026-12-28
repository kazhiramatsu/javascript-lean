import Test262TypedCtorBufferConversion
import Test262TypedSearchRead
import Test262TypedSearchSnapshot
import Test262TypedCtorIndexInput

/-!
Compile a fromIndex expression to the action applied only after
length validation. The offset object retains its receiver and arity.
Conversion of a needle is never requested. Omitted fromIndex and an
explicit undefined have different plans, including at lastIndexOf.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSearch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open ArraySearch (Method Window Offset)
open TypedArrays.Search (Backing Input SnapshotOf observe run Invoked)
open TypedArrayIndex (Valid Classified route has fetch)
open TypedCtorNew (Made Source)

open TypedCtorIndex (Hooks)

abbrev Response := Objects.Completion (Option Offset) × Bool

def reply (x : Number) (detach := false) : Response :=
  (.normal (some (ArraySearch.truncate x)),detach)

def From.plan : From → Option Response
  | .absent => some (.normal none,false)
  | .literal (.big _) | .symbol => some (.typeError,false)
  | .literal x => do return reply (← ArrayScripts.primitiveNumber x)
  | .returning n => some (reply (.ofNat n))
  | .poison => some (.throwValue TypedCtorBuffer.Coercion.exception,false)
  | .detach => some (reply .posZero true)

inductive Converted : From → Response → Prop where
  | omitted : Converted .absent (.normal none,false)
  | numeric : ArrayScripts.primitiveNumber d = some x → Converted (.literal d) (reply x)
  | big : Converted (.literal (.big z)) (.typeError,false)
  | symbol : Converted .symbol (.typeError,false)
  | valueOf : (let h := Hooks.mk n 0
              DataViewPrimitive.Converted (h.projection false) (h.output false)) →
              Converted (.returning n) (reply (.ofNat n))
  | thrown : (∀ s, TypedCtorBuffer.Coercion.Raised s) →
      Converted .poison (.throwValue TypedCtorBuffer.Coercion.exception,false)
  | detached : (∀ s, TypedCtorBuffer.Coercion.From s (some 0)
      (.normal (TypedArrayBrands.number 0),TypedCtorBuffer.Coercion.realm s.drop)) →
      Converted .detach (reply .posZero true)

theorem converted {x : From} {out : Response} (ok : x.plan = some out) : Converted x out := by
  cases x with
  | absent => cases ok;exact .omitted
  | symbol => cases ok;exact .symbol
  | returning n => cases ok;exact .valueOf ((Hooks.mk n 0).called false)
  | poison => cases ok;exact .thrown TypedCtorBuffer.Coercion.thrown
  | detach => cases ok;exact .detached (fun s => TypedCtorBuffer.Coercion.called s 0)
  | literal d =>
    cases d with
    | big => cases ok;exact .big
    | _ =>
      rw [From.plan] at ok
      obtain ⟨_,seen,last⟩ := Assign.bind_some_iff.mp ok
      cases last
      exact .numeric seen
      all_goals intro z impossible; cases impossible

def Needle.value : Needle → V
  | .absent => .undef
  | .literal v => .primitive v
  | .array _ | .poison => .object 6

def Needle.Ready (m : Method) : Needle → Prop
  | .absent | .literal _ => True
  | .array v =>
    (∃ obj, Arrays.literal (some 0) [some (.primitive v)] = some obj) ∧
    ∀ d, ArraySearch.equal m (.primitive d) (.object 6) = false
  | .poison =>
    let o := ({} : Object).put Conversion.valueOfKey (.fresh (.object 7))
    o.own Conversion.valueOfKey = some (.fresh (.object 7)) ∧
    ∀ d, ArraySearch.equal m (.primitive d) (.object 6) = false

theorem Needle.ready (m : Method) (n : Needle) : n.Ready m := by
  cases n with
  | absent | literal => trivial
  | array => exact ⟨⟨_,rfl⟩,fun _ => (ArraySearch.uncoerced ..).2⟩
  | poison => exact ⟨rfl,fun _ => (ArraySearch.uncoerced ..).2⟩

def Expected.answer : Expected → Objects.Completion V
  | .returns x => .normal (.primitive x)
  | .caught true => .throwValue TypedCtorBuffer.Coercion.exception
  | .caught false => .typeError

def active (xs : Column) (gone : Bool) := if gone then none else some xs.length

def Call.problem (c : Call) (xs : Column) (out : Response) : Input Bool :=
  ⟨c.method,c.needle.value,active xs,fun _ => out,cells xs⟩

def Call.small (c : Call) (xs : Column) (out : Response) :=
  match out.1 with
  | .normal off => compact (ArraySearch.window c.method xs.length off)
  | _ => true

theorem captures {xs : Column} {a : Snapshot} (ok : Stored a xs)
    {c : Call} {out : Response} (fit : c.small xs out = true)
    (call : Calls Unit) (h : Heap Unit) (fuel : Nat) :
    TypedArrays.Search.Faithful (backing a call h fuel) (c.problem xs out) false := by
  intro n off t initial converted
  have len : xs.length = n + 1 := Option.some.inj initial
  change out = (.normal off,t) at converted
  cases converted
  rw [Call.small] at fit
  rw [← len]
  exact stable ok (c.problem xs (.normal off,t)) _ (ArraySearch.window_length ..) fit t call h fuel

def Call.check (host : Bool) (xs : Column) (c : Call) :=
  match c.start.plan with
  | none => false
  | some out => c.small xs out &&
      decide (run (c.problem xs out) false = (c.expected.answer,host))

structure Call.Proved (host : Bool) (xs : Column) (a : Snapshot) (c : Call) : Prop where
  needle : c.needle.Ready c.method
  action : ∃ out, Converted c.start out ∧
    ∀ call : Calls Unit, ∀ h : Heap Unit, ∀ fuel : Nat,
      Invoked (backing a call h fuel) (c.problem xs out) false (c.expected.answer,host)

theorem Call.proved {host : Bool} {xs : Column} {a : Snapshot} (ok : Stored a xs)
    {c : Call} (yes : c.check host xs = true) : c.Proved host xs a := by
  rw [check] at yes
  cases eligible : c.start.plan with
  | none => rw [eligible] at yes;cases yes
  | some out =>
    rw [eligible] at yes
    obtain ⟨fit,result⟩ := Bool.and_eq_true_iff.mp yes
    refine ⟨Needle.ready _ _,out,converted eligible,fun call h fuel => ?_⟩
    exact (TypedArrays.Search.run_iff (captures ok fit call h fuel)).mp
      (of_decide_eq_true result)
end JsProof.Test262.TypedSearch
