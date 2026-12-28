import Test262RegExpOperandRead

/-! One assertion compares test with a following non-null exec
observation. These are two calls on one retained literal. Stateful
methods can therefore disagree even on an identical text operand. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompare
open Objects
open StringScripts (World)
open RegExpOperand (Operand)
open RegExpCursor (Context Evaluate create invoke Invoked invoked)
open RegExpSteps (ops)

inductive Use where
  | saved
  | operand (arg : Operand)
  deriving Lean.ToExpr

structure Program where
  hoisted : Option String
  stored : Option Operand
  literal : RegExpSyntax.Literal
  first : Use
  second : Use
  deriving Lean.ToExpr

def hold (h : World) : Option Operand → Option (Option Objects.Value × World)
  | none => some (none,h)
  | some arg => do
    let (v,t) ← arg.eval h
    return (some v,t)

def Use.eval (v : Option Objects.Value) : Use → Evaluate
  | .saved => fun h => do return (← v,h)
  | .operand arg => arg.eval

theorem saved (v : Objects.Value) (h : World) : Use.saved.eval (some v) h = some (v,h) := rfl

def nonNull : Objects.Value → Option Bool
  | .primitive .null => some false
  | .object _ => some true
  | _ => none

theorem builtin_non_null (a : RegExpCore.AnswerId) :
    nonNull (RegExpUnit.external a) = some a.isSome := by cases a <;> rfl

theorem same_input {c : Context} {s : Values.Text} (valid : Values.Text.Representable s)
    (lookup : RegExpExec.Read c.library h c.id RegExpExec.execKey
      (.normal (.object StringMatchIterator.builtinExec),h))
    (ran : RegExpCore.exec ops c.slots h (.object c.id) (Strings.Composition.text s) =
      some (.normal answer,t)) :
    RegExpUnit.test c.library h (.object c.id) (Strings.Composition.text s) =
      some (.normal answer.isSome,t) := by
  rw [Context.library,RegExpCore.test_agrees valid c.branded lookup,ran]
  rfl

def compare (c : Context) (h : World) (v : Option Objects.Value) (a b : Use) :
    Option World := do
  let (.normal (.primitive (.flag yes)),t) ← invoke c .test h (a.eval v) | none
  let (.normal answer,u) ← invoke c .exec t (b.eval v) | none
  if nonNull answer = some yes then some u else none

def Compared (c : Context) (h : World) (v : Option Objects.Value) (a b : Use) (u : World) :=
  ∃ yes t answer, Invoked c .test h (a.eval v) (.normal (.primitive (.flag yes)),t) ∧
    Invoked c .exec t (b.eval v) (.normal answer,u) ∧ nonNull answer = some yes

theorem compared (ok : compare c h v a b = some u) : Compared c h v a b u := by
  obtain ⟨⟨response,t⟩,tested,rest⟩ := Assign.bind_some_iff.mp ok
  cases response with
  | typeError | throwValue => cases rest
  | normal x =>
    cases x with
    | object | symbol => cases rest
    | primitive d =>
      cases d with
      | flag yes =>
        dsimp only at rest
        obtain ⟨⟨response,w⟩,executed,done⟩ := Assign.bind_some_iff.mp rest
        cases response with
        | typeError | throwValue => cases done
        | normal answer =>
          change (if nonNull answer = some yes then some w else none) = some u at done
          split at done
          next result =>
            cases done
            exact ⟨yes,t,answer,invoked tested,invoked executed,result⟩
          next => cases done
      | _ => cases rest

def execute (p : Program) : Option World := do
  let (v,t) ← hold (RegExpOperand.start p.hoisted) p.stored
  let (c,h) := create p.literal t
  compare c h v p.first p.second

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ v t u, hold (RegExpOperand.start p.hoisted) p.stored = some (v,t) ∧
    let (c,h) := create p.literal t
    Compared c h v p.first p.second u

theorem verified (ok : check p = true) : Verified p := by
  cases hit : execute p with
  | none => rw [check,hit] at ok;cases ok
  | some u =>
    obtain ⟨⟨v,t⟩,stored,rest⟩ := Assign.bind_some_iff.mp hit
    dsimp only at rest
    refine ⟨v,t,u,stored,?_⟩
    cases made : create p.literal t with
    | mk c h => rw [made] at rest;exact compared rest

end JsProof.Test262.RegExpCompare
