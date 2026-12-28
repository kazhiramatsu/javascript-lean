import Test262StatementPairMeaning

/-!
A Script-level consequence and two independent strictness checks. This layer includes no string compilation and no ambient bindings under the admitted names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StatementPair
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Object ObjectId Descriptor)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open ArrowBindings (Store Closure)
open AnnexProperty (allowed permit)
open Objects.TopLevel (Env)

/-- In this projection the bindings at risk are all fresh, and the
realm supplies immutable identities for Object, Function and Array. -/
def start := fresh {} ArrowBindings.initial

def execute (strict : Bool) (p : Program) := run (.script strict) p start

def Verified (strict : Bool) (p : Program) :=
  ∃ v u, Ran (.script strict) p start v u

theorem verified_iff {strict p} :
    (execute strict p).isSome = true ↔ Verified strict p := by
  constructor
  · intro h
    cases ok : execute strict p with
    | none => rw [ok] at h; cases h
    | some r =>
      obtain ⟨v,u⟩ := r
      exact ⟨v,u,run_iff.mp ok⟩
  · rintro ⟨v,u,h⟩
    rw [execute,run_iff.mpr h]
    rfl

def check (p : Program) :=
  (execute false p).isSome && (execute true p).isSome

def Effects (p : Program) := ∀ strict, Verified strict p

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  rw [check,Bool.and_eq_true,verified_iff,verified_iff]
  exact ⟨fun h b => by cases b <;> first | exact h.1 | exact h.2,fun h => ⟨h false,h true⟩⟩

/-- Class declarations keep C as a mutable outer binding. The class body
contains no code that can export its inner constant. -/
theorem script_class {strict last entered u}
    (prepared : prepare (.script strict) ⟨.cls,last⟩ start = some entered)
    (ready : introduction entered = some u) :
    let (i,_) := makeClass entered.heap
    u.env.read (.script strict) (key "C") = some (.object i) ∧
      (u.env.assign (.script strict) (key "C") .undef).isSome = true ∧
      u.env.target.own (key "C") = none := by
  cases last <;> cases prepared <;> cases ready <;> exact ⟨rfl,rfl,rfl⟩

theorem Ran.behavior {place p s v u} (ok : Ran place p s v u) :
    ∃ entered t last, prepare place p s = some entered ∧ p.first.run entered = some t ∧
      Produces t p.last last u ∧ v = carry (place.prior p.first) last ∧
      StatementPair.statements place p entered = some (.normal v,u) := by
  obtain ⟨e,h,k⟩ := ok.statements
  obtain ⟨j,t,x,g,a,b,eq⟩ := ok
  cases Option.some.inj (h.symm.trans g)
  exact ⟨e,t,x,h,a,produces_iff.mp b,eq,k⟩

theorem script_fn {strict last entered}
    (prepared : prepare (.script strict) ⟨.fn,last⟩ start = some entered) :
    let (i,h) := FunctionNew.ordinary start.heap "fn" 0
    entered.heap = h ∧
    entered.env.target.own (key "fn") = some (.data (.object i) true true false) := by
  cases last <;> cases prepared <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.StatementPair
