import Test262ErrorCauseRun

/-!
String-hint conversion of primitive messages and a single declared string-returning method. The numeric input syntax is limited to exactly 42. A separate bridge ties this constant to the binary64 formatting and parsing modules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateFields
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open Objects.Conversion (toStringKey)
open Objects.ErrorText (messageKey nameKey)
open ErrorRender (text noGetters)
open ErrorCause (hidden causeKey errorsKey Extension Changed)
open ErrorIdentity (Target place seed Ready)
abbrev V := Objects.Value
abbrev Store := ErrorIdentity.Store

def p := Target.here.proto .aggregate
def ctor := Target.here.ctor .aggregate
def empty := ErrorIdentity.emptyList .here
def blank := ErrorRender.make p none

inductive Message where
  | absent | undef | null | number | flag (b : Bool) | text (s : Text) | custom (s : Text)
  deriving Repr, Lean.ToExpr

def Message.render : Message → Option Text
  | .absent | .undef => none
  | .null => some (ascii "null")
  | .number => some (ascii "42")
  | .flag b => some (ascii (if b then "true" else "false"))
  | .text s | .custom s => some s

def Message.good (m : Message) := (m.render.map Strings.allowed).getD true

def Message.raw (receiver : ObjectId) : Message → V
  | .absent | .undef => .undef
  | .null => .primitive .null
  | .number => .primitive (.number (.ofNat 42))
  | .flag b => .primitive (.flag b)
  | .text s => ErrorRender.text s
  | .custom _ => .object receiver

def number (n : Number) : Option Text := if n = .ofNat 42 then some (ascii "42") else none
def ops (receiver fn : ObjectId) (s : Text) : Strings.Ops (List ObjectId) :=
  { ErrorRender.ops noGetters with
    codec := {(ErrorRender.ops noGetters).codec with number := number}
    conversion := {
      get h i k := Objects.get noGetters h i k (.object i) h.nodes.length
      callable _ v := decide (v = .object fn)
      call h method this args :=
        if method = .object fn ∧ this = .object receiver ∧ args = [] then
          some (.normal (text s),h)
        else none } }

def object (fn : ObjectId) := ErrorCause.plain.put toStringKey (.fresh (.object fn))

structure Input (h : Store) where
  receiver : ObjectId
  fn : ObjectId
  custom : h.node receiver = some (object fn)

theorem method {h : Store} (valid : Ready h) (x : Input h)
    (s : Text) (ok : Strings.allowed s = true) :
    Strings.toText (ops x.receiver x.fn s) h (.object x.receiver) = some (.normal s,h) := by
  let op := ops x.receiver x.fn s
  have fuel : 2 ≤ h.nodes.length := Nat.le_trans (by decide) valid.length
  have ext : Get noGetters h x.receiver (.symbol 1) (.object x.receiver) 2 (.normal .undef,h) :=
    ⟨none,.parent x.custom rfl rfl (.missing (valid.keeps 0 {} rfl) rfl rfl),.absent⟩
  have key : Get noGetters h x.receiver toStringKey (.object x.receiver) 2 (.normal (.object x.fn),h) :=
    ⟨_,.own x.custom (Object.own_put _ _ _),.data⟩
  have called : op.conversion.call h (.object x.fn) (.object x.receiver) [] =
      some (.normal (text s),h) :=
    ite_eq_left ⟨rfl,rfl,rfl⟩
  have usable : op.conversion.callable h (.object x.fn) = true := decide_eq_true rfl
  have read : op.conversion.get h x.receiver toStringKey = some (.normal (.object x.fn),h) :=
    get_iff.mp (key.mono fuel)
  have first : Conversion.Attempts op.conversion h x.receiver toStringKey
      (.normal (some (text s)),h) := .called read usable called
  have passed : Conversion.Exotic.Converts op.conversion op.toPrimitive h (some .string)
      (.object x.receiver) (.normal (text s),h) :=
    Conversion.Exotic.FromObject.fallback (method:=.undef) (get_iff.mp (ext.mono fuel)) rfl
      (.immediate first)
  refine Strings.coerce_iff.mpr (.value passed ?_)
  change (if Strings.allowed s then some (Objects.Completion.normal s) else none) = _
  rw [ok];rfl

def extracted (v : V) (op : Strings.Ops (List ObjectId)) (h : Store) : Option Text → Prop
  | none => v = .undef
  | some s => v ≠ .undef ∧ Strings.toText op h v = some (.normal s,h)

theorem convert {h : Store} (valid : Ready h) {m : Message} (good : m.good = true)
    (receiver fn : ObjectId) (custom : ∀ s, m = .custom s → h.node receiver = some (object fn)) :
    extracted (Message.raw receiver m) (ops receiver fn (m.render.getD [])) h m.render := by
  cases m with
  | absent | undef => rfl
  | flag b => cases b <;> exact ⟨(by intro e;cases e),rfl⟩
  | null | number => exact ⟨(by intro e;cases e),rfl⟩
  | custom s => exact ⟨(by intro e;cases e),method valid ⟨receiver,fn,custom s rfl⟩ s good⟩
  | text s =>
    refine ⟨(by intro e;cases e),?_⟩
    change Strings.allowed s = true at good
    change (if Strings.allowed s then some (Objects.Completion.normal s) else none).map
      (fun r => (r,h)) = _
    rw [good];rfl

end JsProof.Test262.AggregateFields
