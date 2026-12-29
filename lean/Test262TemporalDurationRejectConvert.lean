import Test262TemporalDurationRejectCall

/-!
Argument conversion distinguishes the required object in with from the
string alternative in arithmetic methods. A duration string always needs
a P designator, even when it begins with a sign. A non-string primitive
has no string coercion step in this conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalDurationReject
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)

def designator : Text → Bool
  | 80::_ | 112::_ => true
  | _ => false

def prefixOK : Text → Bool
  | 43::t | 45::t => designator t
  | t => designator t

def primitive (update : Bool) : Values.Datum → Option Fault
  | .text s => if update then some .type else if prefixOK s then none else some .range
  | _ => some .type

inductive PrimitiveFailure : Bool → Values.Datum → Fault → Prop where
  | undefined {u} : PrimitiveFailure u .undef .type
  | null {u} : PrimitiveFailure u .null .type
  | boolean {u b} : PrimitiveFailure u (.flag b) .type
  | number {u n} : PrimitiveFailure u (.number n) .type
  | big {u n} : PrimitiveFailure u (.big n) .type
  | objectRequired {s} : PrimitiveFailure true (.text s) .type
  | missingDesignator {s} : prefixOK s = false → PrimitiveFailure false (.text s) .range

theorem primitive_fails {u v f} (h : primitive u v = some f) : PrimitiveFailure u v f := by
  cases v with
  | undef => cases h; exact .undefined
  | null => cases h; exact .null
  | flag => cases h; exact .boolean
  | number => cases h; exact .number
  | big => cases h; exact .big
  | text t =>
    cases u with
    | true => cases h; exact .objectRequired
    | false =>
      cases ok : prefixOK t with
      | true => rw [primitive,ok] at h; cases h
      | false => rw [primitive,ok] at h; cases h; exact .missingDesignator ok

inductive Failure (w : World S) (c : Call) (i : ObjectId) : V → Fault → Prop where
  | primitive {v f} : PrimitiveFailure c.updates v f → Failure w c i (.primitive v) f
  | symbol {n} : Failure w c i (.symbol n) .type
  | arithmetic {j f xs} : c.updates = false → Rejected w j {} xs f →
      Failure w c i (.object j) f
  | update {j d f xs} : c.updates = true → w.internal i = some (.duration d) →
      Rejected w j d xs f → Failure w c i (.object j) f

variable {S : Type} {r : Realm} {w t : World S} {s : Site} {e : TypeErrorInfo} {fn i j : ObjectId} {a : Shape} {ks : List Part} {xs : Fields} {d : Duration} {f : Fault} {c : Call} {x : V}

theorem from_object (h : Context r e fn c i w) (stored : Stored r fn w a j)
    (ok : outcome c.defaults a.fields = some f) : Failure w c i (.object j) f := by
  have failed := rejected stored h.clean ok
  cases update : c.updates with
  | false => rw [Call.zero update] at failed; exact .arithmetic update failed
  | true => exact .update update (h.receiver update) failed

end JsProof.Test262.TemporalDurationReject
