import Test262RegExpThrowPosition

/-! The source can exercise a fresh inline argument or a reassigned
lastIndex. Optional earlier capture assertions run on this same regexp.
The caught value must be the actual thrown string. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpThrow
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpCursor (Context Method)

inductive Site where
  | input
  | position (earlier : Option RegExpArray.Row) (s : Text)
  deriving Lean.ToExpr

structure Program where
  source : RegExpSyntax.Literal
  method : Method
  fields : StringCast.Fields
  site : Site
  expected : Text
  deriving Lean.ToExpr

def initial : World :=
  let h := RegExpOperand.initial
  let i := RegExpIterator.symbolId
  let sym := (h.node i).getD {}
  let key := PrimitiveHome.key "toPrimitive"
  let value := Objects.Value.symbol Symbols.Constant.toPrimitive.id
  h.setNode i (sym.put key (.data value false false false))

def symbols : List RegExpMatch.Lookup :=
  [⟨RegExpIterator.globalId,PrimitiveHome.key "Symbol",.object RegExpIterator.symbolId⟩,
   ⟨RegExpIterator.symbolId,PrimitiveHome.key "toPrimitive",.symbol Symbols.Constant.toPrimitive.id⟩]

theorem intrinsic : RegExpMatch.Resolved initial symbols := RegExpMatch.resolved rfl

def start (p : Program) := RegExpCursor.create p.source initial

def prime (c : Context) (h : World) : Option RegExpArray.Row → Option World
  | none => some h
  | some row => RegExpArray.step c h row

def Primed (c : Context) (h : World) (prior : Option RegExpArray.Row) (u : World) : Prop :=
  match prior with
  | none => h = u
  | some row => RegExpArray.Checked c h row u

theorem primed (ok : prime c h prior = some u) : Primed c h prior u := by
  cases prior with
  | none => exact Option.some.inj ok
  | some row => exact RegExpArray.checked ok

def execute (p : Program) : Option (Objects.Value × World) :=
  let (c,h) := start p
  match p.site with
  | .input => subject c p.method h p.fields
  | .position earlier s => do
    let u ← prime c h earlier
    offset c p.method u p.fields s

def Executed (p : Program) (reason : Objects.Value) (t : World) : Prop :=
  let (c,h) := start p
  match p.site with
  | .input => Subject c p.method h p.fields reason t
  | .position earlier s => ∃ u, Primed c h earlier u ∧ Offset c p.method u p.fields s reason t

theorem executed (ok : execute p = some (reason,t)) : Executed p reason t := by
  unfold execute at ok
  unfold Executed
  cases eq : p.site with
  | input =>
    rw [eq] at ok
    exact subject_failed ok
  | position earlier s =>
    rw [eq] at ok
    obtain ⟨u,previous,hit⟩ := Assign.bind_some_iff.mp ok
    exact ⟨u,primed previous,offset_failed hit⟩

def check (p : Program) :=
  match execute p with
  | some (.primitive (.text actual),_) => Harness.same (.text actual) (.text p.expected)
  | _ => false

def Verified (p : Program) :=
  ∃ actual t, Executed p (.primitive (.text actual)) t ∧
    Harness.same (.text actual) (.text p.expected) = true

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next actual t hit => exact ⟨actual,t,executed hit,ok⟩
  next => cases ok

end JsProof.Test262.RegExpThrow
