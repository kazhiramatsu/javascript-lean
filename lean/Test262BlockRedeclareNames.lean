import Test262EvalCellsDispatch
import Test262CompletionFlowSwitch
import Test262JumpBlockBinding
import Test262FunctionNewRealm

/-!
Project a single globally declared name. Uncalled function bodies have a separate declaration list. A statement-list empty completion preserves a directive; CaseBlockEvaluation explicitly supplies undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockRedeclare
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take)
open FunctionNew.Read (Reader)
open Objects (Object Descriptor)
open Objects.Properties (Applied)
open Completions (Scalar)
open Completions.Flow (Clause chooseCases)

inductive Kind where
  | functionDecl | variableDecl
  deriving Lean.ToExpr, DecidableEq

/-- One projected name. A function declaration has priority even if a var
comes later in source order. Multiple vars create a single binding. -/
def collapse : List Kind → Option Kind
  | [] => none
  | .functionDecl :: _ => some .functionDecl
  | .variableDecl :: xs => (collapse xs).or (some .variableDecl)

theorem function_first {xs} :
    collapse xs = some .functionDecl ↔ Kind.functionDecl ∈ xs := by
  induction xs with
  | nil => exact ⟨fun h => (nomatch h), fun h => nomatch h⟩
  | cons a xs ih =>
    cases a with
    | functionDecl => exact ⟨fun _ => .head _,fun _ => rfl⟩
    | variableDecl =>
      rw [collapse,List.mem_cons]
      cases h : collapse xs with
      | none =>
        rw [h] at ih
        exact ⟨fun h => (nomatch h),fun h => (nomatch ih.mpr (h.resolve_left (by decide)))⟩
      | some k =>
        rw [h] at ih
        exact ⟨fun h => .inr (ih.mp h),fun h => ih.mpr (h.resolve_left (by decide))⟩

def vars : Nat → List Kind
  | 0 => []
  | n+1 => .variableDecl :: vars n

theorem duplicates (n : Nat) : collapse (vars (n+1)) = some .variableDecl := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (collapse (vars (n+1))).or _ = _
    rw [ih]
    rfl

theorem either_order (left right : Nat) :
    collapse (vars left ++ .functionDecl :: vars right) = some .functionDecl := by
  apply function_first.mpr
  induction left with
  | zero => exact .head _
  | succ _ ih => exact .tail _ ih

inductive Program where
  | ordinary (before after : Nat)
  | blockVar (extra : Nat)
  | dormant (extra : Nat)
  | branch (fallback : Bool)
  deriving Lean.ToExpr

def Program.global : Program → List Kind
  | .ordinary a b => vars a ++ .functionDecl :: vars b
  | .blockVar n => vars (n+1)
  | .dormant _ => [.functionDecl]
  | .branch _ => []

def Program.name : Program → String
  | .ordinary .. | .blockVar _ => "f"
  | .dormant _ => "x"
  | .branch _ => "g"

def clause (fallback : Bool) : Clause String :=
  (if fallback then none else some (.bool true),"g")

theorem selected (fallback : Bool) :
    chooseCases (.bool true) [clause fallback] = [clause fallback] := by
  cases fallback <;> rfl

def directive (strict : Bool) :=
  if strict then Completions.returned (.text (ascii "use strict")) else Completions.empty

def Program.last : Program → Completions.Completion
  | .branch _ => Completions.empty.withUndefined.finishBreak
  | _ => Completions.empty

def result (strict : Bool) (p : Program) :=
  (Completions.append (directive strict) p.last).asValue

theorem declaration_value (strict : Bool) (p : Program) (empty : p.last = Completions.empty) :
    result strict p = if strict then .text (ascii "use strict") else .undef := by
  rw [result,empty,Completions.append_empty]
  cases strict <;> rfl

theorem switch_value (strict fallback : Bool) : result strict (.branch fallback) = .undef := by
  cases strict <;> rfl

end JsProof.Test262.BlockRedeclare
