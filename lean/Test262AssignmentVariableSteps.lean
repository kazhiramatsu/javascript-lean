import Test262AssignmentVariableChain

/-!
Hoisting precedes execution. Each observed result uses the output heap
of the preceding expression. An if-with-throw checks the complement of
the branch condition.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentVariable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open Objects.Compound.Env (Record Context Resolves resolve_iff)
open Objects.Compound.Property (Expression)
open CompoundAccess (constant)
open JsProof.Test262.Runtime (Lexeme)

def Comparison.accepts (left right : V) : Comparison → Bool
  | .same => decide (left = right)
  | .strict => ObjectBox.strict left right
  | .distinct => !ObjectBox.strict left right

def Expr.assign (x : String) (e : Expr) : Expr :=
  ⟨.binding x :: e.targets,e.value⟩

def Expr.result (strict : Bool) (h : World) (e : Expr) : Option (V × World) := do
  let (.normal v,t) ← e.run strict h | none
  return (v,t)

def Expr.execute (strict : Bool) (h : World) (e : Expr) : Option World := do
  return (← e.result strict h).2

def Command.step (strict : Bool) (h : World) : Command → Option World
  | .declare _ none => some h
  | .declare x (some e) => (e.assign x).execute strict h
  | .effect e => e.execute strict h
  | .compare how a b => do
    let (x,t) ← a.result strict h
    let (y,u) ← b.result strict t
    guard (how.accepts x y)
    return u

def Command.Ran (strict : Bool) (h t : World) : Command → Prop
  | .declare _ none => t = h
  | .declare x (some e) => ∃ v, (e.assign x).Evaluated strict h v t
  | .effect e => ∃ v, e.Evaluated strict h v t
  | .compare how a b => ∃ x u y, a.Evaluated strict h x u ∧ b.Evaluated strict u y t ∧
      how.accepts x y = true

def steps (strict : Bool) (h : World) : List Command → Option World
  | [] => some h
  | c::cs => do steps strict (← c.step strict h) cs

inductive Steps (strict : Bool) : World → List Command → World → Prop where
  | done : Steps strict h [] h
  | next : c.Ran strict h t → Steps strict t cs u → Steps strict h (c::cs) u

variable {strict : Bool} {e : Expr} {c : Command} {cs : List Command} {v : V} {h t u : World}

theorem result_iff : e.result strict h = some (v,t) ↔ e.Evaluated strict h v t := by
  rw [Expr.result,←eval_iff]
  constructor
  · intro ok
    obtain ⟨⟨status,_⟩,ran,done⟩ := unpack ok
    cases status <;> cases done
    exact ran
  · intro ran; rw [ran];rfl

theorem execute_iff : e.execute strict h = some t ↔ ∃ v, e.Evaluated strict h v t := by
  unfold Expr.execute
  constructor
  · intro ok
    obtain ⟨⟨v,_⟩,ran,done⟩ := unpack ok
    cases done
    exact ⟨v,result_iff.mp ran⟩
  · rintro ⟨_,ran⟩; exact repack (result_iff.mpr ran) rfl

theorem step_iff : c.step strict h = some t ↔ c.Ran strict h t := by
  cases c with
  | declare name init =>
    cases init with
    | none => exact ⟨fun ok => (Option.some.inj ok).symm,fun eq => congrArg some (Eq.symm eq)⟩
    | some => exact execute_iff
  | effect => exact execute_iff
  | compare how a b =>
    rw [Command.step,Command.Ran]
    constructor
    · intro ok
      obtain ⟨⟨x,u⟩,left,next⟩ := unpack ok
      obtain ⟨⟨y,_⟩,right,next⟩ := unpack next
      obtain ⟨_,pass,done⟩ := unpack next
      cases done
      exact ⟨x,u,y,result_iff.mp left,result_iff.mp right,guarded pass⟩
    · rintro ⟨_,_,_,left,right,pass⟩
      refine repack (result_iff.mpr left) (repack (result_iff.mpr right)
        (repack (x := ()) ?_ rfl))
      rw [pass];rfl

theorem steps_iff : steps strict h cs = some u ↔ Steps strict h cs u := by
  induction cs generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok; exact .done
    · intro ok;cases ok;rfl
  | cons c cs ih =>
    rw [steps]
    constructor
    · intro ok
      obtain ⟨_,first,more⟩ := unpack ok
      exact .next (step_iff.mp first) (ih.mp more)
    · intro ok
      cases ok with
      | next first more => exact repack (step_iff.mpr first) (ih.mpr more)
end JsProof.Test262.AssignmentVariable
