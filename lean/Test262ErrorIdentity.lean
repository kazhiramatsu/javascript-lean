import Test262ErrorIdentityRead

/-!
The approved proposition requires the exact helper and cross-Realm profile. Constructor presence follows the current edition. Fake errors are rejected regardless of the value of a successful stack read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorIdentity
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (tags text ownsData)
open ErrorFamily (Family)

def passes : Program → Bool
  | .checks _ cs => !cs.isEmpty && cs.all agrees
  | .fake b | .ctor b => decide (b = false)
  | .named s => decide (s = ascii "isError")

def Fake (expected : Bool) :=
  (∀ call, Get call sample.2 unfinished.nodes.length stackKey (.object unfinished.nodes.length) 3
    (.normal .undef,sample.2)) ∧
  ∀ s, isError (disguised s) (.object fakeId) = expected

theorem fake_iff : Fake b ↔ b = false := by
  have miss (s : V) : isError (disguised s) (.object fakeId) = false :=
    (copy_fails s ErrorRender.noGetters).2.2.2.2.2.2.2
  exact ⟨fun p => (p.2 .undef).symm.trans (miss _),fun eq => ⟨absent_read,fun s => (miss s).trans eq.symm⟩⟩

def Runs : Program → Prop
  | .checks _ cs => (!cs.isEmpty) = true ∧ ∃ t, Sequence seed cs t ∧ Ready t
  | .fake b => Fake b
  | .ctor b => NotConstructor b
  | .named s => Named s

def approved (profile : Profile) (p : Program) : Bool :=
  decide (p.profile = profile) && passes p

def Observed (profile : Profile) (p : Program) : Prop :=
  p.profile = profile ∧ Runs p

theorem passes_iff : passes p = true ↔ Runs p := by
  cases p with
  | checks profile cs =>
    rw [passes,Bool.and_eq_true,agrees_iff ready]
    exact and_congr Iff.rfl ⟨fun ⟨t,h⟩ => ⟨t,h,h.final ready⟩,fun ⟨t,h,_⟩ => ⟨t,h⟩⟩
  | fake => exact decide_eq_true_iff.trans fake_iff.symm
  | ctor => exact decide_eq_true_iff.trans ctor_iff.symm
  | named => exact decide_eq_true_iff.trans named_iff.symm

theorem approved_iff : approved profile p = true ↔ Observed profile p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,passes_iff]
  rfl

def Pass (profile : Profile) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed profile p

theorem verified {raw header body : String} {ts p profile}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved profile p = true) (strict : Bool) :
    Pass profile strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass profile strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved profile p = true := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr run⟩

end JsProof.Test262.ErrorIdentity
