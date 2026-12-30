import Test262RegExpPrototypeSurfaceRead

/-! Descriptor allocation is threaded over every sameValue call.
The comparison of property names never supplies a prototype property
or the return value of a getter to the operational model. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpPrototypeSurface
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpFlags (Flag)
open RegExpDisplay (Render)
open IntrinsicOwn (Reads)
open RegExpPrototypeForeign

def inputs : List Input := .flags :: fields.map Input.field

def accepts (kv : Text × Values.Datum) (i : Input) :=
  decide (i.key = .string kv.1) && Harness.same i.expected kv.2

def testPair (kv : Text × Values.Datum) := inputs.any (accepts kv)

def check (p : Program) :=
  compareKeys (chars p.list p.extra) &&
    p.checks.all testPair && Harness.same (.text rendered) (.text p.display) && Strings.allowed p.probe

theorem chosen (kv : Text × Values.Datum) {xs : List Input}
    (ok : xs.any (accepts kv) = true) :
    ∃ i : Input, i.key = Key.string kv.1 ∧ Harness.same i.expected kv.2 = true := by
  induction xs with
  | nil => cases ok
  | cons i xs ih =>
    rw [List.any_cons] at ok
    cases hit : accepts kv i with
    | false => rw [hit] at ok; exact ih ok
    | true =>
      obtain ⟨name,value⟩ := (Bool.and_eq_true _ _).mp hit
      exact ⟨i,of_decide_eq_true name,value⟩

inductive Observations (render : Render) :
    World → List (Text × Values.Datum) → World → Prop where
  | endList : Observations render h [] h
  | next (i : Input) : i.key = .string k → Local render h i t →
      Harness.same i.expected value = true → Observations render t tail u →
      Observations render h ((k,value) :: tail) u

theorem observations (root : Rooted h) (render : Render)
    {xs : List (Text × Values.Datum)} (ok : xs.all testPair = true) : ∃ t, Observations render h xs t ∧ Rooted t := by
  induction xs generalizing h with
  | nil => exact ⟨h,.endList,root⟩
  | cons kv xs ih =>
    obtain ⟨yes,more⟩ := (Bool.and_eq_true _ _).mp ok
    obtain ⟨i,keyName,same⟩ := chosen kv (xs := inputs) yes
    obtain ⟨t,read,stable⟩ := evaluated root render i
    obtain ⟨u,later,keep⟩ := ih stable more
    exact ⟨u,.next i keyName read same later,keep⟩

structure Verified (p : Program) : Prop where
  global : Published .home
  table : Surface (chars p.list p.extra)
  matched : Harness.same (.text rendered) (.text p.display) = true
  execution : ∀ render, ∃ t, Observations render start p.checks t ∧
    Reads t Side.home.proto (key "toString") (.object (Side.home.atId 17)) ∧
    RegExpToString.Executed (unitOps render) t Side.home.rx (.normal rendered,t) ∧
    Rejections render t p.pattern p.flags p.probe p.argument

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨rest,size⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨first,shown⟩ := (Bool.and_eq_true _ _).mp rest
  obtain ⟨surfaceKey,inputsOK⟩ := (Bool.and_eq_true _ _).mp first
  refine ⟨published _,compared surfaceKey,shown,?_⟩
  intro render
  obtain ⟨t,trace,keep⟩ := observations initial render inputsOK
  refine ⟨t,trace,?_,display keep _ _,rejections keep _ size⟩
  exact IntrinsicOwn.reads (keep (prototype .home).1) (w := true) (e := false) (c := true) rfl

end JsProof.Test262.RegExpPrototypeSurface
