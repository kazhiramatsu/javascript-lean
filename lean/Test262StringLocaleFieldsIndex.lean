import Test262StringLocaleFieldsLoop
import Test262StringCaseProjectionRead

/-! A fixed index access also reads both string lengths and checks
that neither missing property can change the preceding comparison. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringLocaleFields
open Objects
open StringScripts (World evaluate)
open Values (Text Number)
open StringLocale (initial site)
open StringCaseChecks (missing Missing)
abbrev Pair := StringCaseProjection.Program

def indexed (p : Pair) : Option World := do
  let (x,h) ← StringLocaleLegacy.invoke p.call initial
  if (Number.ofNat x.length).strictEqual (.ofNat p.expected.length) then
    let a ← missing h x "index"
    let b ← missing a p.expected "index"
    let c ← missing b x "input"
    let d ← missing c p.expected "input"
    let (u,t) ← StringIndexRead.read d x p.index
    let (v,z) ← StringIndexRead.read t p.expected p.index
    if Harness.strict u v then return z else none
  else none

def pairCheck (p : Pair) := (indexed p).isSome

def Indexed (p : Pair) :=
  StringLocale.Listed p.direction ∧
  ∃ x h a b c d u t v z, StringLocaleLegacy.Invoked initial p.call x h ∧
    StringUnitLoop.Measured x p.expected ∧ Missing h x "index" a ∧
    Missing a p.expected "index" b ∧ Missing b x "input" c ∧
    Missing c p.expected "input" d ∧ StringIndexRead.Read d x p.index u t ∧
    StringIndexRead.Read t p.expected p.index v z ∧ Harness.strict u v = true

theorem indexed_ok {p : Pair} (ok : pairCheck p = true) : Indexed p := by
  cases hit : indexed p with
  | none => rw [pairCheck,hit] at ok;cases ok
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
        exact ⟨StringLocale.listed _,x,h,a,b,c,d,u,t,v,z,StringLocaleLegacy.invoked call,
          ⟨rfl,rfl,size⟩,StringCaseChecks.missing_read first,StringCaseChecks.missing_read second,
          StringCaseChecks.missing_read third,StringCaseChecks.missing_read fourth,
          StringIndexRead.verified left,StringIndexRead.verified right,equal⟩
      next => cases done
    next => cases rest

end JsProof.Test262.StringLocaleFields
