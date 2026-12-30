import ObjectIntlLocaleKind
import ObjectIntlLocaleConvert
import ObjectIntlLocaleValue

/-!
The normal object-valued option path of ECMA-402 §15.1.1. ToString is evaluated immediately after a string option getter. The numeric option below is already boolean. The only admitted firstDayOfWeek response is undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleGetterOrder
open Values (Text)

inductive Slot where
  | field (kind : LocaleOptions.Kind)
  | numeric
  deriving Repr, DecidableEq, Lean.ToExpr

def Slot.name : Slot → String
  | .field k => k.name
  | .numeric => "numeric"

def order : List Slot := [.field .language,.field .script,.field .region,.field .variants,
  .field .calendar,.field .collation,.field .weekday,.field .cycle,.field .casing,
  .numeric,.field .numbering]

def earlier := order.filter (fun x => decide (x ≠ .field .variants))

theorem order_agrees : order.map Slot.name = Options.names .locale := rfl
theorem earlier_agrees : earlier.map (fun x => Options.field x.name) =
    LocaleOptions.oldSchedule := rfl

variable {S : Type}

def read (call : Calls S) (i : ObjectId) (k : Slot) (h : Heap S) :=
  Objects.get call h i (Options.field k.name) (.object i) 2

def interpret (ops : Strings.Ops S) (k : Slot) (v : Value) (h : Heap S) : Option (Heap S) :=
  match k,v with
  | .field .weekday,.primitive .undef => some h
  | .numeric,.primitive (.flag _) => some h
  | .field k,.object n => if k = .weekday then none else do
    let (.normal s,t) ← Strings.toText ops h (.object n) | none
    if k.admits s then some t else none
  | _,_ => none

inductive Interpreted (ops : Strings.Ops S) : Slot → Value → Heap S → Heap S → Prop where
  | omitted : Interpreted ops (.field .weekday) .undef h h
  | boolean : Interpreted ops .numeric (.primitive (.flag b)) h h
  | text {k : LocaleOptions.Kind} : k ≠ .weekday →
      Strings.Coerced ops h (.object n) .string ops.codec.asText (.normal s,t) →
      k.Valid s → Interpreted ops (.field k) (.object n) h t

variable {call : Calls S} {ops : Strings.Ops S} {i : ObjectId} {h t u : Heap S}

theorem interpreted {k v} (ok : interpret ops k v h = some t) : Interpreted ops k v h t := by
  unfold interpret at ok
  split at ok
  · cases ok; exact .omitted
  · cases ok; exact .boolean
  next k n =>
      split at ok
      · contradiction
      next allowed =>
        obtain ⟨⟨c,r⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
        cases c with
        | normal text =>
          change (if k.admits text then some r else none) = some t at done
          split at done
          next valid => cases done; exact .text allowed (Strings.coerce_iff.mp hit) (k.admits_iff.mp valid)
          next => contradiction
        | _ => contradiction
  · contradiction

def scan (call : Calls S) (ops : Strings.Ops S) (i : ObjectId) :
    List Slot → Heap S → Option (Heap S)
  | [],h => some h
  | k::ks,h => do
    let (.normal v,t) ← read call i k h | none
    scan call ops i ks (← interpret ops k v t)

inductive Trace (call : Calls S) (ops : Strings.Ops S) (i : ObjectId) :
    List Slot → Heap S → Heap S → Prop where
  | done {h : Heap S} : Trace call ops i [] h h
  | next {k : Slot} {h t u w : Heap S} : Get call h i (Options.field k.name) (.object i) 2 (.normal v,t) →
      Interpreted ops k v t u → Trace call ops i ks u w → Trace call ops i (k::ks) h w

theorem traced {ks : List Slot} (ok : scan call ops i ks h = some t) : Trace call ops i ks h t := by
  induction ks generalizing h with
  | nil => cases ok; exact .done
  | cons k ks ih =>
    rw [scan] at ok
    obtain ⟨⟨r,u⟩,got,done⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | normal v =>
      obtain ⟨_,converted,rest⟩ := Assign.bind_some_iff.mp done
      exact .next (get_iff.mpr got) (interpreted converted) (ih rest)
    | _ => contradiction

end JsProof.Objects.Intl.LocaleGetterOrder
