import Test262StringAbruptRead

/-! A catch assertion on a string exception. The failed initializer
cannot assign its var. The lexical catch binding is removed on exit. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCaught
open Objects
open Values (Text)
open StringScripts (World)
open StringCoercion (Frame Call)
open StringCalls (Method)

structure Guard where
  result : String
  binder : String
  expected : Text
  deriving Lean.ToExpr

def observe (g : Guard) (msg : Text) (z : World) : Bool :=
  decide (msg = g.expected ∧ z.extra.read g.result = some .undef ∧ z.extra.read g.binder = none)

def Observed (g : Guard) (msg : Text) (z : World) :=
  z.extra.read g.result = some .undef ∧
    ((StringCast.Frame.mk z []).write g.binder (.primitive (.text msg))).heap.extra.read
      g.binder = some (.primitive (.text msg)) ∧
    Harness.strict (.text msg) (.text g.expected) = true ∧ z.extra.read g.binder = none

theorem observed (ok : observe g msg z = true) : Observed g msg z := by
  obtain ⟨eq,initial,absent⟩ := of_decide_eq_true ok
  exact ⟨initial,StringCast.read_back _ _ _,by rw [eq];exact decide_eq_true rfl,absent⟩

def check (m : Method) (c : Call) (f : Frame) (g : Guard) : Bool :=
  match StringAbrupt.execute m c f with
  | some ⟨.throwValue (.primitive (.text s)),z,_⟩ => observe g s z
  | _ => false

def Caught (m : Method) (c : Call) (f : Frame) (g : Guard) :=
  ∃ s z events, StringAbrupt.Thrown m c f (.primitive (.text s)) z events ∧ Observed g s z

theorem caught (ok : check m c f g = true) : Caught m c f g := by
  unfold check at ok
  split at ok
  next hit => exact ⟨_,_,_,StringAbrupt.thrown hit,observed ok⟩
  next => cases ok

def call (name : String) (args : List StringCalls.Input) : Call :=
  ⟨.plain (.name name),args⟩

open TypedArrayBrands (Tokens)
open StringScripts.Parser (Scope)
open StringCaseChecks.Parser (diagnostic)

def parse (env : Scope) (base key : String) : Tokens → Option (List StringCalls.Input × Guard)
  | .word "try" :: .lc :: .word "var" :: .word result :: .gt :: .word receiver ::
      .dot :: .word used :: .lp :: xs => do
    guard (env.safe result && env.values.contains base && receiver == base && key == used)
    let (args,.semi :: tail) ← StringCoercion.Parser.arguments env (xs.length+1) xs | none
    let (binder,msg) ← StringAbrupt.Parser.handler (env.bind result false) (← diagnostic [] tail)
    return (args,⟨result,binder,msg⟩)
  | _ => none

end JsProof.Test262.StringCaught
