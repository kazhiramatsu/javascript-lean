import Test262StringIndexRead

/-! One casing invocation, three guarded projections, then indexed
reads of both primitive strings in source order. Only the accessed
index is compared. The test need not compare the two entire values. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCaseProjection
open Objects
open Values (Text Number Datum)
open StringScripts (World)
open StringCaseLegacy (initial)
open StringCaseChecks (missing Missing)

structure Program where
  source : Text
  direction : Strings.Casing.Direction
  expected : Text
  index : Nat
  deriving Lean.ToExpr

def Program.call (p : Program) : StringCaseLegacy.Invocation :=
  ⟨.plain (StringCalls.Parser.datum (.text p.source)),p.direction⟩

def run (p : Program) : Option World := do
  let (x,h) ← StringCaseLegacy.invoke p.call initial
  if (Number.ofNat x.length).strictEqual (.ofNat p.expected.length) then
    let a ← missing h x "index"
    let b ← missing a p.expected "index"
    let c ← missing b x "input"
    let d ← missing c p.expected "input"
    let (u,t) ← StringIndexRead.read d x p.index
    let (v,z) ← StringIndexRead.read t p.expected p.index
    if Harness.strict u v then return z else none
  else none

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  StringGuard.Listed (StringCase.method p.direction) ∧
  ∃ x h a b c d u t v z, StringCaseLegacy.Invoked initial p.call x h ∧
    StringUnitLoop.Measured x p.expected ∧ Missing h x "index" a ∧
    Missing a p.expected "index" b ∧ Missing b x "input" c ∧
    Missing c p.expected "input" d ∧ StringIndexRead.Read d x p.index u t ∧
    StringIndexRead.Read t p.expected p.index v z ∧ Harness.strict u v = true

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  cases hit : run p with
  | none => rw [check,hit] at ok;cases ok
  | some last =>
    obtain ⟨⟨x,h⟩,call,rest⟩ := Assign.bind_some_iff.mp hit
    dsimp only at rest
    split at rest
    next size =>
      obtain ⟨a,first,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨b,second,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨c,third,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨d,fourth,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨⟨u,t⟩,left,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨⟨v,z⟩,right,done⟩ := Assign.bind_some_iff.mp rest
      dsimp only at done
      split at done
      next equal =>
        exact ⟨StringGuard.listed _,x,h,a,b,c,d,u,t,v,z,StringCaseLegacy.invoked call,
          ⟨rfl,rfl,size⟩,StringCaseChecks.missing_read first,StringCaseChecks.missing_read second,
          StringCaseChecks.missing_read third,StringCaseChecks.missing_read fourth,
          StringIndexRead.verified left,StringIndexRead.verified right,equal⟩
      next => cases done
    next => cases rest

end JsProof.Test262.StringCaseProjection
