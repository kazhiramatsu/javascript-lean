import Test262CompoundEnvRealm
import Test262AnnexLocalRead

/-!
Ordinary strict function code has no Annex B publication step. The block environment exists between two independent try statements. Its f is callable but inaccessible before and after that scope. Errors preserve heap identity through the catch assignments and the final constructor reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ActivationScope
open GeneratorMeta (V key ascii num str flag unpack repack)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AnnexEval (Reader)
open ObjectBox (World put)
open CompoundEnv (referenceError referenceMatch)

inductive Branch where
  | block | selected | fallback
  deriving Lean.ToExpr

def Branch.form : Branch → AnnexEval.Form
  | .block => .block
  | .selected => .selectedCase
  | .fallback => .fallback

theorem selected (b : Branch) : b.form.selected = some .f := by cases b <;> rfl

def initial : World := put (put CompoundEnv.initial "err1" .undef) "err2" .undef

/-- Only f can be bound by the nested lexical environment. -/
def resolve (binding : Option V) (h : World) := binding.or (ObjectBox.lookup h "f")

def attempt (binding : Option V) (h : World) : Objects.Outcome ObjectBox.State V :=
  match resolve binding h with
  | some v => (.normal v,h)
  | none =>
    let (error,t) := referenceError h
    (.throwValue error,t)

def caught (name : String) (binding : Option V) (h : World) :=
  match attempt binding h with
  | (.throwValue error,t) => put t name error
  | (_,t) => t

theorem unbound (missing : resolve binding h = none) (name : String) :
    let (error,t) := referenceError h
    attempt binding h = (.throwValue error,t) ∧
    caught name binding h = put t name error ∧ h.node h.nodes.length = none ∧
    t.node h.nodes.length = some {prototype := some (CompoundEnv.ctor+1)} := by
  rw [caught,attempt,missing]
  exact ⟨rfl,rfl,h.allocate_fresh {prototype := some (CompoundEnv.ctor+1)},
    h.node_allocate {prototype := some (CompoundEnv.ctor+1)}⟩

theorem shadows (outer : World) :
    let (fn,t) := ObjectBox.generated outer .undef
    resolve (some fn) t = some fn ∧
    (∀ name, caught name (some fn) t = t) ∧
    resolve none t = resolve none outer := ⟨rfl,fun _ => rfl,rfl⟩

structure Trial where
  first : World
  closure : V
  after : World
  final : World

def execute (b : Branch) (h : World) : Option Trial := do
  let first := caught "err1" none h
  let some .f := b.form.selected | none
  let (fn,t) := ObjectBox.generated first .undef
  let last := caught "err2" none t
  some ⟨first,fn,t,last⟩

def first := caught "err1" none initial
def created := ObjectBox.generated first .undef
def last := caught "err2" none created.2
def trace : Trial := ⟨first,created.1,created.2,last⟩

theorem exact_trace (b : Branch) : execute b initial = some trace := by
  cases b <;> rfl

def observed (h : World) (name : String) :=
  match ObjectBox.lookup h name with
  | none => false
  | some v => referenceMatch h v

theorem reference_errors :
    attempt none initial = (.throwValue (.object 24),(referenceError initial).2) ∧
    attempt none created.2 = (.throwValue (.object 27),(referenceError created.2).2) ∧
    ObjectBox.lookup last "err1" = some (.object 24) ∧ ObjectBox.lookup last "err2" = some (.object 27) ∧
    Objects.Value.object 24 ≠ .object 27 ∧ ObjectBox.lookup last "f" = none ∧
    observed last "err1" = true ∧ observed last "err2" = true :=
  ⟨rfl,rfl,rfl,rfl,(by intro bad; cases bad),rfl,rfl,rfl⟩

theorem closure_only :
    created.1 = .object 25 ∧ ObjectBox.callable created.2 25 = true ∧
    attempt (some created.1) created.2 = (.normal (.object 25),created.2) ∧
    ObjectBox.lookup created.2 "f" = none ∧ ObjectBox.lookup created.2 "err1" = some (.object 24) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def strictBlock (strict : Bool) (b : Branch) : Option Trial := do
  let .true := strict | none
  let out ← execute b initial
  let .true := observed out.final "err1" | none
  let .true := observed out.final "err2" | none
  pure out

theorem block_iff : strictBlock strict b = some out ↔ strict = true ∧ out = trace := by
  cases strict
  · exact ⟨(by intro h;cases h),fun ⟨h,_⟩ => nomatch h⟩
  · rw [strictBlock,exact_trace]
    change some trace = some out ↔ _
    exact ⟨fun eq => ⟨rfl,(Option.some.inj eq).symm⟩,fun ⟨_,eq⟩ => congrArg some eq.symm⟩

end JsProof.Test262.ActivationScope
