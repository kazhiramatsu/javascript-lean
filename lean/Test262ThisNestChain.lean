import Test262ThisForward

/-!
Strictness belongs to the source context of an ordinary function. This layer proves the effective mode at any finite depth and connects the plain-call receiver with typeof. The fresh Script global object has no callable slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisNest
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (Store V typeofValue)
open FunctionThis (initial)
open ThisForward (dispatch root Frame)

inductive Form where
  | declaration | assigned | immediate
  deriving Lean.ToExpr, DecidableEq

structure Closure where
  form : Form
  directive : Bool
  deriving Lean.ToExpr

def Closure.mode (f : Closure) (outer : Bool) := outer || f.directive

/-- Ordinary code nested to any finite depth. -/
def effective (strict : Bool) : List Closure → Bool
  | [] => strict
  | c::cs => effective (c.mode strict) cs

theorem inherited (cs : List Closure) : effective true cs = true := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact ih

theorem strict_iff (cs : List Closure) (strict : Bool) :
    effective strict cs = true ↔ strict = true ∨ ∃ c ∈ cs, c.directive = true := by
  induction cs generalizing strict with
  | nil =>
    exact ⟨.inl,fun h => h.elim id (fun ⟨_,mem,_⟩ => nomatch mem)⟩
  | cons c cs ih =>
    rw [effective,ih,Closure.mode,Bool.or_eq_true]
    constructor
    · rintro ((direct|here)|⟨a,mem,yes⟩)
      · exact .inl direct
      · exact .inr ⟨_,.head _,here⟩
      · exact .inr ⟨_,.tail _ mem,yes⟩
    · rintro (direct|⟨a,mem,yes⟩)
      · exact .inl (.inl direct)
      · cases mem with
        | head => exact .inl (.inr yes)
        | tail _ mem => exact .inr ⟨_,mem,yes⟩

theorem append (left right : List Closure) (strict : Bool) :
    effective strict (left ++ right) = effective (effective strict left) right := by
  induction left generalizing strict with
  | nil => rfl
  | cons c cs ih => exact ih (c.mode strict)

def bare (mode : Bool) := if mode then Objects.Value.undef else root

theorem entered (mode : Bool) (s : Store) :
    dispatch mode s .undef .plain = some (.normal (bare mode),s) ∧
    Frame mode s .undef (bare mode) s :=
  ⟨(ThisForward.contrast mode .plain s).1,
    ThisForward.dispatch_iff.mp (ThisForward.contrast mode .plain s).1⟩

def classified (v : V) := str (typeofValue initial v)

theorem tag (mode : Bool) :
    classified (bare mode) = if mode then str "undefined" else str "object" := by
  cases mode <;> rfl

theorem absent_iff (strict : Bool) (cs : List Closure) :
    classified (bare (effective strict cs)) = str "undefined" ↔
      strict = true ∨ ∃ c ∈ cs, c.directive = true := by
  rw [← strict_iff,tag]
  cases effective strict cs
  · exact ⟨fun h => (by cases h),fun h => nomatch h⟩
  · exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem unchanged (outer strict : Bool) (inner : Closure) :
    Frame (outer || strict) initial .undef (bare (outer || strict)) initial ∧
    Frame (inner.mode (outer || strict)) initial .undef
      (bare (inner.mode (outer || strict))) initial :=
  ⟨(entered ..).2,(entered ..).2⟩

end JsProof.Test262.ThisNest
