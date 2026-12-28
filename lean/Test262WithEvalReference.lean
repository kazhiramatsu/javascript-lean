import ObjectCompoundEnv
import Test262ScopeEvalInner
import Test262PropertyHelper
import Test262GeneratorMetaEval
import Test262ReturnFlowCall

/-!
Resolve the entire reference once, keeping the owner through right-hand-side effects. Ordinary with lookup uses HasBinding with the unscopables flag. None is unsupported and cannot establish an observed exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithEval
open Objects
open GeneratorMeta (key ascii unpack repack)

variable {S : Type}

def context (s : Type) (name : String) (strict : Bool := false) : Compound.Env.Context s :=
  ⟨ascii name,strict,0,fun _ _ _ h => (.throwValue .undef,h),
    fun _ _ => none,fun _ _ _ => none,fun h => (.object 14,h)⟩

def environment := Compound.Env.Record.object 1 true
def globalScope := Compound.Env.Record.object 0 false

def claim (c : Compound.Env.Context S) (chain : List Compound.Env.Record)
    (owner : Compound.Env.Record) (h : Heap S) : Option (Heap S) := do
  let (.normal (some r),t) ← Compound.Env.resolve c h chain | none
  guard (r = owner)
  pure t

theorem claim_iff {c : Compound.Env.Context S} {scope r h t} :
    claim c scope r h = some t ↔ Compound.Env.Resolves c h scope (.normal (some r),t) := by
  constructor
  · intro ok
    obtain ⟨⟨result,u⟩,found,ok⟩ := unpack ok
    cases result with
    | normal resolved =>
      cases resolved with
      | some owner =>
        obtain ⟨_,same,ok⟩ := unpack ok
        cases ok
        cases ScopeEval.allowed same
        exact Compound.Env.resolve_iff.mp found
      | none => cases ok
    | _ => cases ok
  · intro ok
    have same : guard (r = r) = some () := by simp [guard]
    exact repack (Compound.Env.resolve_iff.mpr ok) (repack same rfl)

abbrev RHS (s : Type) := Heap s → Option (Objects.Value × Heap s)

def assign (c : Compound.Env.Context S) (chain : List Compound.Env.Record)
    (r : Compound.Env.Record) (right : RHS S) (h : Heap S) :
    Option (Objects.Value × Heap S) := do
  let t ← claim c chain r h
  let (v,u) ← right t
  let (.normal (),w) ← Compound.Env.write c u r v | none
  pure (v,w)

def Assigned (c : Compound.Env.Context S) (chain : List Compound.Env.Record)
    (r : Compound.Env.Record) (right : RHS S) (h : Heap S) (v : Objects.Value) (w : Heap S) :=
  ∃ t u, Compound.Env.Resolves c h chain (.normal (some r),t) ∧ right t = some (v,u) ∧
    Compound.Env.write c u r v = some (.normal (),w)

theorem assign_iff {c : Compound.Env.Context S} {chain r rhs h v w} :
    assign c chain r rhs h = some (v,w) ↔ Assigned c chain r rhs h v w := by
  constructor
  · intro ok
    obtain ⟨t,claimed,ok⟩ := unpack ok
    obtain ⟨⟨v,u⟩,ran,ok⟩ := unpack ok
    obtain ⟨⟨result,w⟩,wrote,ok⟩ := unpack ok
    cases result with
    | normal resultValue =>
      cases resultValue; cases ok
      exact ⟨t,u,claim_iff.mp claimed,ran,wrote⟩
    | _ => cases ok
  · rintro ⟨_,_,claim,ran,wrote⟩
    exact repack (claim_iff.mpr claim) (repack ran (repack wrote rfl))

def fetch (c : Compound.Env.Context S) (chain : List Compound.Env.Record)
    (owner : Compound.Env.Record) (h : Heap S) : Option (Objects.Value × Heap S) := do
  let t ← claim c chain owner h
  let (.normal (_,v),u) ← Compound.Env.read c t (some owner) | none
  pure (v,u)

theorem fetch_iff {c : Compound.Env.Context S} {chain owner h v u} :
    fetch c chain owner h = some (v,u) ↔
      ∃ t, Compound.Env.Resolves c h chain (.normal (some owner),t) ∧
        Compound.Env.read c t (some owner) = some (.normal (owner,v),u) := by
  constructor
  · intro ok
    obtain ⟨t,claimed,ok⟩ := unpack ok
    obtain ⟨⟨result,w⟩,ran,ok⟩ := unpack ok
    cases result with
    | normal pair =>
      obtain ⟨r,x⟩ := pair
      cases ok
      cases Compound.Env.retained ran
      exact ⟨t,claim_iff.mp claimed,ran⟩
    | _ => cases ok
  · rintro ⟨_,claim,ran⟩
    exact repack (claim_iff.mpr claim) (repack ran rfl)

theorem skips_mask {c : Compound.Env.Context S} {h t scope}
    (no : Compound.Env.has c h environment = some (.normal false,t)) :
    Compound.Env.resolve c h (environment::scope) = Compound.Env.resolve c t scope := by
  rw [Compound.Env.resolve,no]
  rfl

end JsProof.Test262.WithEval
