import Test262TemporalMonthTypeSample

/-!
ParseMonthCode performs ToPrimitive with the string hint and requires a String result. Template interpolation performs the same conversion followed by ToString. A symbol takes the literal-message branch. The boxed case reaches its own arrow via Get and calls it with zero arguments.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthType
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii str)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan prepared)
open TemporalISOResolution (Context site keys supported leading)
open Conversion (toStringKey)
open Values (Datum)
open Assign (lengthKey indexKey)
variable {S : Type} {w t u v z : World S} {r : Realm} {e : TypeErrorInfo}
  {f : Family} {a i j fn n : Nat} {strict : Bool} {xs : Bag} {x y : V}
variable {q : Sample} {qs : List Sample} {vs : List V}

def display (i j n : Nat) (calls : Calls S) : Conversion.Operations S where
  get h a k := Objects.get calls h a k (.object a) 2
  callable _ v := decide (v = .object j)
  call h method receiver args :=
    if method = .object j ∧ receiver = .object i ∧ args = [] then
      some (.normal (numeral n),h)
    else none

theorem boxed (env : Environment r e fn f w) (held : Boxed r fn i j w)
    (n : Nat) (calls : Calls S) :
    Conversion.Exotic.FromObject (display i j n calls) 1 w.heap i (some .string)
      (.normal (numeral n),w.heap) := by
  obtain ⟨o,root,stop,absent⟩ := env.missing
  have miss : (display i j n calls).get w.heap i (.symbol 1) =
      some (.normal .undef,w.heap) :=
    get_iff.mp ⟨_,.parent held.active rfl rfl (.missing root absent stop),.absent⟩
  have get : (display i j n calls).get w.heap i toStringKey =
      some (.normal (.object j),w.heap) :=
    get_iff.mp ⟨_,.own held.active (Object.own_put _ _ _),.data⟩
  have call : (display i j n calls).call w.heap (.object j) (.object i) [] =
      some (.normal (numeral n),w.heap) := by
    dsimp only [display]
    rw [ite_eq_left ⟨rfl,rfl,rfl⟩]
  exact .fallback miss rfl (.immediate (.called get (decide_eq_true rfl) call))

def output : Sample → V → V
  | .box n,_ => numeral n
  | _,v => v

def primitive : V → Bool
  | .object _ | .primitive (.text _) | .primitive .undef => false
  | _ => true

inductive Converted (r : Realm) (fn : ObjectId) (w : World S) : Sample → V → Prop where
  | direct {q x : _} : (∀ ops, Conversion.Exotic.Converts ops 1 w.heap (some .string) x
      (.normal (output q x),w.heap)) → Converted r fn w q x
  | object {i j n : Nat} : Boxed r fn i j w →
      (∀ calls, Conversion.Exotic.FromObject (display i j n calls) 1 w.heap i (some .string)
        (.normal (numeral n),w.heap)) → Converted r fn w (.box n) (.object i)

theorem converted (env : Environment r e fn f w) (held : Backed r fn w q x) :
    Converted r fn w q x ∧ primitive (output q x) = true := by
  cases held with
  | number | big | flag | null | symbol => exact ⟨.direct (fun _ => rfl),rfl⟩
  | box _ h => exact ⟨.object h (boxed env h _),rfl⟩

def isSymbol : V → Bool
  | .symbol _ => true
  | _ => false

inductive Message (r : Realm) (fn : ObjectId) (w : World S) (q : Sample) (x : V) : Prop where
  | symbol : isSymbol x = true → Message r fn w q x
  | template {s : Text} : isSymbol x = false → Converted r fn w q x →
      codec.asText (output q x) = some (.normal s) → Message r fn w q x

theorem message (env : Environment r e fn f w) (held : Backed r fn w q x) :
    Message r fn w q x := by
  have cv := (converted env held).1
  cases held with
  | symbol => exact .symbol rfl
  | number ok | box ok _ => exact .template rfl cv (digit ok).1
  | big ok => exact .template rfl cv (digit ok).2
  | @flag b => cases b <;> exact .template rfl cv rfl
  | null => exact .template rfl cv rfl

end JsProof.Test262.TemporalMonthType
