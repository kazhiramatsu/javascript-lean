import Test262TemporalAPI
import Test262IntrinsicOwnRead
import Test262IntrinsicOwnObserve
import ObjectGlobalBinding

/-!
An own getter is never called by getOwnPropertyDescriptor. Initializing
the top-level const records the newly allocated descriptor object in a
lexical binding, leaving the Script global object untouched.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TemporalGetter
open Objects IntrinsicOwn
open ProtoRealm.Read (take word)

abbrev Tokens := IntrinsicOwn.Tokens
def lexAll := IntrinsicOwn.lexAll

structure Program where
  family : String
  property : String
  assertions : List Assertion
  deriving Lean.ToExpr

def Program.site (p : Program) : Address :=
  ⟨["Temporal",p.family,"prototype"],p.property⟩

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "const",.word "descriptor",.eq,.word "Object",.dot,
    .word "getOwnPropertyDescriptor",.lp,.word "Temporal",.dot] ts
  let (family,ts) ← word ts
  let (property,ts) ← IntrinsicOwn.Read.ascii (← take [.dot,.word "prototype",.comma] ts)
  let rest ← take [.rp,.semi] ts
  return ⟨family,property,← IntrinsicOwn.Read.assertions none "descriptor" rest.length rest⟩

def shape := Shape.getter false true
def field (g : ObjectId) := Descriptor.accessor (some g) none false true

def registered (property : String) (names : List String) : Bool :=
  names.any (fun k => decide (property = k))

theorem member {property : String} {names : List String}
    (ok : registered property names = true) : property ∈ names := by
  unfold registered at ok
  induction names with
  | nil => cases ok
  | cons k ks ih =>
    rw [List.any_cons,Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok with rfl | more
    · exact .head _
    · exact .tail _ (ih more)

def check (p : Program) : Bool :=
  registered p.property (TemporalAPI.getters p.family) && !p.assertions.isEmpty &&
    p.assertions.all (Assertion.check p.site shape.sample)

def binding := GeneratorMeta.key "descriptor"

def Bound (strict : Bool) (global : Object) (j : ObjectId) : Prop :=
  ∃ (before after : TopLevel.Env),
    (TopLevel.Env.mk global []).declare (.script strict) binding .constant = some before ∧
    before.read (.script strict) binding = none ∧
    before.initialize binding (.object j) = some after ∧
    after.read (.script strict) binding = some (.object j) ∧
    after.target = global ∧ ∀ v, after.assign (.script strict) binding v = none

theorem bound (strict : Bool) (global : Object) (j : ObjectId) : Bound strict global j :=
  ⟨_,_,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

def Executed (strict : Bool) (p : Program) {S : Type} (global : Object)
    (callable : ObjectId → Prop) (h : Heap S) (holder proto g : ObjectId) : Prop :=
  ∃ j t, getOwnDescriptor h holder proto p.site.key = some (.normal (.object j),t) ∧
    Fresh h t proto j (field g) ∧ j ≠ holder ∧ Bound strict global j ∧
    HasSlot t holder p.site.key (field g) ∧
    Observed p.site callable t holder j p.assertions

def Verified (strict : Bool) (p : Program) : Prop :=
  p.property ∈ TemporalAPI.getters p.family ∧ p.assertions.isEmpty = false ∧
    ∀ (S : Type) (global : Object) (callable : ObjectId → Prop)
      (h : Heap S) (holder proto g : ObjectId),
      HasSlot h holder p.site.key (field g) → callable g →
        Executed strict p global callable h holder proto g

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨member ok.1.1,ok.1.2,?_⟩
  intro S global callable h holder proto g slot fn
  obtain ⟨o,node,own⟩ := slot
  obtain ⟨j,t,hit,fresh⟩ := returned node own proto
  have kept : HasSlot t holder p.site.key (field g) := ⟨o,fresh.preserves node,own⟩
  have valid : WellFormed callable (field g) := by
    intro x s e c eq
    cases eq
    exact fn
  have matchShape : shape.Matches (field g) := ⟨g,rfl⟩
  exact ⟨j,t,hit,fresh,fresh.distinct node,bound strict global j,kept,
    observed matchShape kept fresh.result valid ok.2⟩

theorem realized {p : Program} {strict : Bool} (ok : Verified strict p) :
    ∃ h : Heap Unit, Executed strict p {} (· = 1) h 0 2 1 := by
  let o := ({} : Object).put p.site.key (field 1)
  let h : Heap Unit := ⟨[o,{},{}],()⟩
  exact ⟨h,ok.2.2 Unit {} _ h 0 2 1 ⟨o,rfl,Object.own_put _ _ _⟩ rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalGetter
