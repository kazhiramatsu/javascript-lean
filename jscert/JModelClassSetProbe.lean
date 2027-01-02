import JModelAsyncMachine
import Test262ClassSets

/-!
A call to the v-mode matcher records the exact scalar input and answer.
The helper calls the matcher once on the join, then falls back to
individual strings only if that answer differs from its expectation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ClassSetProbe
open RegExp.Sets Values Flow.Linear
open RegExp.Property (text)
open AsyncMachine (Ends)
abbrev Input := List Nat
abbrev Log := List (Input × Bool)
variable {p : Pattern} {x : Input} {parts : List Input} {want : Bool} {s t : Log}

def probe (p : Pattern) (x : Input) : Code Log Bool :=
  .read fun old =>
    let found := RegExp.Sets.test p x
    .write ((x,found)::old) (.done found)

theorem probe_iff :
    Ends (probe p x) s want t ↔
    RegExp.Sets.test p x = want ∧ t = (x,want)::s := by
  rw [probe,AsyncMachine.relation,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff]
  constructor
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

def Test (p : Pattern) (want : Bool) (x : Input) :=
  Text.Representable (text x) ∧ Decodes (text x) x ∧
    ∀ prior, Ends (probe p x) prior want ((x,want)::prior)

theorem tested : Tested p want x ↔ Test p want x := by
  constructor
  · intro ok
    have truth := (test_iff p x).trans ok.outcome
    have same : RegExp.Sets.test p x = want := by
      cases hx : RegExp.Sets.test p x <;> cases hy : want <;> first | rfl | skip
      · cases truth.mpr hy |>.symm.trans hx
      · cases hy.symm.trans (truth.mp hx)
    exact ⟨ok.valid,ok.input,fun _ => probe_iff.mpr ⟨same,rfl⟩⟩
  · rintro ⟨valid,read,out⟩
    have same := (probe_iff.mp (out [])).1
    exact ⟨valid,read,by rw [← same]; exact (test_iff p x).symm⟩

def fallback (p : Pattern) (want : Bool) : List Input → Code Log Unit
  | [] => .done ()
  | x::rest => (probe p x).bind fun answer => insist (answer == want) (fallback p want rest)

def batch (p : Pattern) (want : Bool) (parts : List Input) : Code Log Unit :=
  (probe p parts.flatten).bind fun answer =>
    if answer = want then .done () else fallback p want parts

def Batch (p : Pattern) (want : Bool) (parts : List Input) :=
  text parts.flatten = (parts.map text).flatten ∧
  Test p (want && !parts.isEmpty) parts.flatten ∧ ∀ x ∈ parts, Test p want x

theorem checks_iff : Checks p want parts ↔ Batch p want parts := by
  constructor
  · exact fun h => ⟨h.join,tested.mp h.combined,fun x member => tested.mp (h.each x member)⟩
  · exact fun h => ⟨h.1,tested.mpr h.2.1,fun x member => tested.mpr (h.2.2 x member)⟩

theorem call (ok : Batch p want parts) (prior : Log) :
    Ends (batch p want parts) prior () ((parts.flatten,want && !parts.isEmpty)::prior) := by
  rw [batch,AsyncMachine.bind]
  refine ⟨_,_,ok.2.1.2.2 prior,?_⟩
  cases parts <;> cases want <;> exact Flow.VM.execution_iff.mpr .done

end JsProof.JSCert.Registered.ClassSetProbe
