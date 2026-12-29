import Test262OperatorTypeofRealm
import Test262RegExpCursorRealm
import ObjectDateRead

/-!
Resolve the actual operand before typeof. A successful new expression exposes its allocated identity, prototype and callability. Error, RegExp and Date instances expose no further slots in this projection. Date() takes arbitrary host text. The RegExp probe has a private subject and does not export its fresh matcher.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorTypeof
open Values (Text Number)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open IntrinsicType (typeOf)
open AnnexProperty (allowed permit)

open ObjectBox (Brand World)
open AccessorCatalogue (resolve Resolved)

/-- The input grammar admits a RegExp created with the literal digit
pattern "0", no flags, and an explicit string argument to exec. Match
success, lookup failure or unsupported matching cannot prove a miss. -/
def miss (s : Text) : Option V := do
  let pattern ← RegExpSyntax.literal "/0/"
  let (c,h) := RegExpCursor.create pattern RegExpCursor.initial
  let (.normal (.primitive .null),_) ←
    RegExpCursor.invoke c .exec h (RegExpCursor.argument s) | none
  pure (.primitive .null)

theorem miss_sound {s v} (ok : miss s = some v) :
    v = .primitive .null ∧
    ∃ pattern t, RegExpSyntax.literal "/0/" = some pattern ∧
      let (c,h) := RegExpCursor.create pattern RegExpCursor.initial
      RegExpCursor.initial.node c.id = none ∧ h.node c.id = some StringFlags.literal ∧
      RegExpCursor.Invoked c .exec h (RegExpCursor.argument s) (.normal v,t) := by
  obtain ⟨pattern,parsed,ok⟩ := unpack ok
  obtain ⟨⟨result,t⟩,ran,ok⟩ := unpack ok
  cases result with
  | normal value =>
    cases value with
    | primitive d =>
      cases d <;> cases ok
      obtain ⟨fresh,node,_⟩ := RegExpCursor.allocated pattern RegExpCursor.initial
      exact ⟨rfl,pattern,t,parsed,fresh,node,RegExpCursor.invoked ran⟩
    | _ => cases ok
  | _ => cases ok

theorem digit_miss : miss (ascii "1") = some (.primitive .null) := rfl

inductive Constructor where
  | object | array | string | boolean | number | date | error | regex
  deriving Lean.ToExpr

def Constructor.name : Constructor → String
  | .object => "Object" | .array => "Array" | .string => "String"
  | .boolean => "Boolean" | .number => "Number" | .date => "Date"
  | .error => "Error" | .regex => "RegExp"

def Constructor.prototype : Constructor → ObjectId
  | .object => Brand.ordinary.prototype | .array => Brand.array.prototype
  | .string => Brand.string.prototype | .boolean => Brand.boolean.prototype
  | .number => Brand.number.prototype | .date => 25 | .error => 26 | .regex => 27

def allocateInstance (h : World) (i : ObjectId) : V × World :=
  let (fresh,t) := h.allocate {prototype := some i}
  (.object fresh,t)

def construct (h : World) (c : Constructor) : Option (V × World) := do
  let .object i ← resolve h global (.field c.name "prototype") | none
  guard (i = c.prototype)
  match c with
  | .object => ObjectBox.applyObject h .construct .undef
  | .array => ObjectBox.literalArray h []
  | .string => ObjectBox.applyObject h .construct (str "")
  | .boolean => ObjectBox.applyObject h .construct (flag false)
  | .number => ObjectBox.applyObject h .construct (num 0)
  | .date =>
    let .finite 0 ← Objects.Dates.Input.eval (.millis 0) | none
    pure (allocateInstance h i)
  | .error | .regex => pure (allocateInstance h i)

theorem constructed (c : Constructor) :
    ∃ t o, construct initial c = some (.object initial.nodes.length,t) ∧
      t.node initial.nodes.length = some o ∧ o.prototype = some c.prototype ∧
      calls t initial.nodes.length = false := by
  cases c <;> exact ⟨_,_,rfl,rfl,rfl,rfl⟩

inductive Expr where
  | direct (v : Values.Datum)
  | current
  | name (p : IntrinsicType.Path)
  | minusInfinity
  | big (b : Big) (wrap : Bool)
  | construct (c : Constructor)
  | function (newTarget : Bool)
  | date
  | exec (subject : Text)
  deriving Lean.ToExpr

def Expr.dynamic : Expr → Bool
  | .function _ => true
  | _ => false

def eval (now : Text) (h : World) : Expr → Option (V × World)
  | .direct x => some (.primitive x,h)
  | .current => some (.object global,h)
  | .name p => do pure (← resolve h global p,h)
  | .minusInfinity => do
    let .primitive (.number n) ← resolve h global (.global "Infinity") | none
    pure (.primitive (.number n.negate),h)
  | .big b wrap => big h b wrap
  | .construct c => construct h c
  | .function newTarget => compile h newTarget
  | .date => do
    let .object i ← resolve h global (.global "Date") | none
    guard (i = 28)
    pure (.primitive (.text now),h)
  | .exec s => do pure (← miss s,h)

def observe (now : Text) (h : World) (e : Expr) : Option (V × World) := do
  let (v,t) ← eval now h e
  pure (typeOf (calls t) v,t)

def Observed (now : Text) (h : World) (e : Expr) (answer : V) (t : World) :=
  ∃ v, eval now h e = some (v,t) ∧ typeOf (calls t) v = answer

theorem observe_iff {now h e v t} :
    observe now h e = some (v,t) ↔ Observed now h e v t := by
  constructor
  · intro ok
    obtain ⟨⟨v,t⟩,ran,ok⟩ := unpack ok
    cases ok
    exact ⟨v,ran,rfl⟩
  · rintro ⟨_,ran,rfl⟩; exact repack ran rfl

theorem clock_irrelevant (first second : Text) (h : World) (e : Expr) :
    observe first h e = observe second h e := by
  cases e with
  | date =>
    unfold observe
    rw [eval,eval]
    cases resolve h global (.global "Date") with
    | none => rfl
    | some val =>
      cases val with
      | object i =>
        by_cases eq : i = 28
        · subst i; rfl
        · simp only [Bind.bind,Option.bind,guard,eq,↓reduceIte]
          rfl
      | _ => rfl
  | _ => rfl

end JsProof.Test262.OperatorTypeof
