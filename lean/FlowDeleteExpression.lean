import FlowDeleteOrdinaryFile
import Test262DeleteScript

/-!
Compile delete expressions without applying GetValue to their operands.
A reference survives parentheses. A call, unary expression or short
circuit produces a value. Only the selected branch executes its effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.DeleteComposition.Script
open DeleteScript
open ObjectBox (World)
open GeneratorMeta (V flag num)
open Flow.Effect (Implements Step)
open Flow.ObjectEffect (normal normal_iff)

abbrev Code := Flow.Plan World Statement Unit
abbrev System := Flow.System World Statement Unit

variable {sys : System} {strict : Bool} {e : DeleteScript.Expr}
  {A B : Type} {s t : World} {v : V}

def atom (f : Step World A) : Code A := .action f "unsupported expression step"

theorem atom_exact (f : Step World A) : Implements sys (atom f) f :=
  Implements.action _ _

theorem pair {x : Code A} {k : A → Code B} {f : Step World A} {b : B}
    {g : A × World → Option (B × World)}
    (first : Implements sys x f)
    (more : ∀ a u, Flow.Runs sys (k a) u b t ↔ g (a,u) = some (b,t)) :
    Flow.Runs sys (x.bind k) s b t ↔ (f s >>= g) = some (b,t) := by
  rw [Flow.Runs.bind_iff]
  constructor
  · rintro ⟨a,u,ran,tail⟩
    rw [first.mp ran]
    exact (more a u).mp tail
  · intro ok
    obtain ⟨⟨a,u⟩,ran,tail⟩ := GeneratorMeta.unpack ok
    exact ⟨a,u,first.mpr ran,(more a u).mpr tail⟩

def erase (strict : Bool) (ref : Ref) : Code Ref :=
  normal (DeleteComposition.apply DeleteOrdinary.hooks strict ref)
    fun b => .done (.value (flag b))

theorem erase_exact (strict : Bool) (ref : Ref) :
    Implements sys (erase strict ref) (fun h => do
      let (.normal b,t) ← Objects.Deletion.apply DeleteOrdinary.hooks strict h ref | none
      value (flag b) t) := by
  intro s out t
  rw [erase,normal_iff]
  dsimp only
  constructor
  · rintro ⟨b,u,ran,done⟩
    rw [apply_exact _ _ _] at ran
    cases done
    dsimp only at ran
    rw [ran]
    rfl
  · intro ok
    obtain ⟨⟨r,u⟩,step,done⟩ := GeneratorMeta.unpack ok
    cases r <;> cases done
    exact ⟨_,_,(apply_exact _ _ _).mpr step,.done⟩

def fetch (strict : Bool) (r : Ref) : Code V :=
  atom (fun s => getValue strict s r)

def expression (strict : Bool) : DeleteScript.Expr → Code Ref
  | .name x => atom (localRef strict x)
  | .member x k => atom (DeleteScript.member strict x k)
  | .text s i => .done (.property (.primitive (.text s)) (num i))
  | .literal x => .done (.value x)
  | .object pairs => .read fun h =>
    let (x,t) := ObjectBox.literalObject h pairs
    .write t (.done (.value x))
  | .construct ctor => (atom (construct strict ctor)).bind fun x => .done (.value x)
  | .call => (atom (call strict)).bind fun x => .done (.value x)
  | .unary op arg => (expression strict arg).bind fun r => atom (applyUnary strict op r)
  | .remove arg => (expression strict arg).bind (erase strict)
  | .either left right =>
    (expression strict left).bind fun ref =>
      (fetch strict ref).bind fun x =>
        if ObjectBox.truth x then .done (.value x) else
          (expression strict right).bind fun other =>
            (fetch strict other).bind fun y => .done (.value y)

theorem expression_exact (strict : Bool) (e : DeleteScript.Expr) :
    Implements sys (expression strict e) (e.evaluate strict) := by
  induction e with
  | name | member => exact atom_exact _
  | text | literal => exact Implements.done _
  | object pairs =>
    intro h r t
    rw [expression,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff,
      DeleteScript.Expr.evaluate]
    dsimp only
    rw [value,Option.some.injEq,Prod.mk.injEq]
  | construct | call =>
    intro s out t
    rw [expression,DeleteScript.Expr.evaluate]
    apply pair (atom_exact _)
    intro x u; exact Implements.done _
  | unary op arg ih =>
    intro s out t
    rw [expression,DeleteScript.Expr.evaluate]
    apply pair ih
    intro r u; exact atom_exact _
  | remove arg ih =>
    intro s out t
    rw [expression,DeleteScript.Expr.evaluate]
    apply pair ih
    intro r u; exact erase_exact _ _
  | either left right l r =>
    intro s out t
    rw [expression,DeleteScript.Expr.evaluate]
    apply pair l
    intro ref u
    dsimp only
    apply pair (atom_exact _)
    intro x z
    dsimp only
    split
    · exact Implements.done _
    · apply pair r
      intro ref w
      dsimp only
      apply pair (atom_exact _)
      intro y u; exact Implements.done _

def result (strict : Bool) (e : DeleteScript.Expr) : Code V :=
  (expression strict e).bind (fetch strict)

theorem result_exact (strict : Bool) (e : DeleteScript.Expr) :
    Implements sys (result strict e) (e.result strict) := by
  intro s out t
  rw [result,DeleteScript.Expr.result]
  apply pair (expression_exact _ _)
  intro ref u; exact atom_exact _

theorem removed_iff :
    Flow.Runs sys (result strict (.remove e)) s v t ↔ Removed strict e s v t :=
  (result_exact _ _).trans DeleteScript.removed_iff

end JsProof.Test262.DeleteComposition.Script
