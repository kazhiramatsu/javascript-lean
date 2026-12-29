import Test262Uint8ImmutableGate
import Test262TypedImmutableGate

/-!
One Uint8Array callback, one transfer and two attempts on the same protected view. Both endian choices quantify over comparison reads and arbitrary getter continuations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Immutable
open JsProof.Values JsProof.Objects
open TypedArrays.Immutable (World)
open ByteConversions (Column)
open TypedImmutableGate (Prepared Built full slots column usable Converted)
open Uint8Guard (Method)

structure Probe where
  input : Text
  expected : Column
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  kind : Kind
  seed : Column
  first : Probe
  second : Probe
  deriving Repr, DecidableEq, Lean.ToExpr

def Kind.arguments (k : Kind) (s : Text) : List Objects.Value :=
  match k with
  | .base64 => [.primitive (.text s),.object 8]
  | .hex => [.primitive (.text s)]

/-- Projection onto the target's immediate prototype and the setter property.
The object table and byte/slot table use the same receiver, object 3.
Allocation 0 is the old buffer, 1 the initial view, 2 the transfer result,
4 and 6 the comparison buffers, 5 and 7 comparison views, 8 the options.
The projection omits all other properties. -/
def dispatch (k : Kind) : Heap Unit :=
  let holder : Object := {properties := [(Uint8Guard.key k.method.key,.data (.object 10) true false true)]}
  ⟨[{}, {}, {}, {prototype := some 9}, {}, {}, {}, {}, {}, holder, {}],()⟩

theorem lookup (k : Kind) (call : Calls Unit) :
    Get call (dispatch k) 3 (Uint8Guard.key k.method.key) (.object 3) 2
      (.normal (.object 10),dispatch k) := by
  apply get_iff.mpr
  cases k <;> rfl

def legal (p : Program) : Bool :=
  decide (p.seed.length ≤ 10 ∧ p.first.expected = p.seed ∧ p.second.expected = p.seed ∧
    p.first.input ≠ [] ∧ p.second.input = []) && p.seed.all usable

/-- A successful throws check precedes the comparison. The result and all
mutable state, including any call log, are quantified for the actual
argument list. The comparison has its own freshly constructed view. -/
structure Tested (k : Kind) (q : Probe) (le : Bool) (xs : Column) (w : World) (b : Nat) : Prop where
  get : ∀ call, Get call (dispatch k) 3 (Uint8Guard.key k.method.key) (.object 3) 2
    (.normal (.object 10),dispatch k)
  denied : ∀ (S A : Type) (resume : Continuation S A) (s : S),
    invoke k (slots .uint8 xs.length) (.object 3) (k.arguments q.input) resume w s = (.typeError,w,s)
  quiet : ∀ resume : Continuation (List Text) Unit,
    invoke k (slots .uint8 xs.length) (.object 3) (k.arguments q.input) resume w [] = (.typeError,w,[])
  contents : TypedSpan.Indexed (full .uint8 xs.length 1) le w.bytes xs
  expected : Converted .uint8 q.expected xs
  comparison : ∃ h, Built .uint8 le xs b h
  lengths : (full .uint8 xs.length 1).length = some xs.length ∧
            (full .uint8 xs.length b).length = some xs.length

structure Ran (p : Program) (le : Bool) (xs : Column) (w : World) : Prop where
  converted : Converted .uint8 p.seed xs
  prepared : Prepared .uint8 le xs w
  stopped : enter (slots .uint8 xs.length) w (.object 3) = .immutable
  first : Tested p.kind p.first le xs w 2
  second : Tested p.kind p.second le xs w 3

open TypedArrayFamily (Features)

structure Runs (p : Program) : Prop where
  shape : legal p = true
  selector : ∀ f : Features, f.immutable = true → TypedImmutableGate.selected f = [.immutable]
  endian : ∀ le, ∃ xs w, Ran p le xs w

theorem tested (prepared : Prepared .uint8 le xs w)
    (exact : xs.all (TypedArrayIndex.exactCell .uint8) = true) (small : xs.length ≤ 10)
    (k : Kind) (q : Probe) (same : Converted .uint8 q.expected xs) (b : Nat) :
    Tested k q le xs w b := by
  have gate := blocked prepared
  refine ⟨lookup k,?_,?_,prepared.indexed,same,TypedImmutableGate.build exact small le b,
    TypedImmutableGate.length ..,TypedImmutableGate.length ..⟩
  · exact fun _ _ resume s => (immutable_first gate k _ resume s).2.2
  · exact fun resume => (immutable_first gate k _ resume []).2.2

def approved := legal

theorem approved_iff : approved p = true ↔ Runs p := by
  refine ⟨fun ok => ⟨ok,fun _ yes => TypedImmutableGate.selection yes,?_⟩,fun ran => ran.shape⟩
  intro le
  rw [approved,legal,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨n,left,right,_⟩,valid⟩ := ok
  have small : (column .uint8 p.seed).length ≤ 10 := by rw [column,List.length_map]; exact n
  have exact := TypedImmutableGate.encodes valid .uint8
  obtain ⟨_,written⟩ := TypedImmutableGate.build exact small le 0
  obtain ⟨w,transfer⟩ := TypedImmutableGate.prepare written small
  have request := TypedImmutableGate.converted valid .uint8
  exact ⟨_,w,request,transfer,blocked transfer,
    tested transfer exact small _ _ (left.symm ▸ request) 2,
    tested transfer exact small _ _ (right.symm ▸ request) 3⟩

end JsProof.Test262.Uint8Immutable
