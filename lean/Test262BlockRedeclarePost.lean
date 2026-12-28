import Test262BlockRedeclareScript
import Test262Reflexivity

/-!
All accepted declaration lists have a proved post-state. Fresh globals are nonconfigurable. Declaration-only statements keep the strict directive value. Switch completion is undefined in both modes.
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

def postFn (x : String) : ScriptState :=
  {(allocate start x) with globals := start.globals.put (key x) (data fnValue)}

def post (strict : Bool) : Program → ScriptState
  | .ordinary _ _ => postFn "f"
  | .blockVar _ => {start with globals := start.globals.put (key "f") (data .undef)}
  | .dormant _ => postFn "x"
  | .branch _ => if strict then allocate start "g" else postFn "g"

theorem ordinary_installed : createFn "f" = some (postFn "f") := by kernel_rfl

theorem dormant_installed : createFn "x" = some (postFn "x") := by kernel_rfl

theorem legacy_installed :
    EvalGlobal.write (allocate legacy "g") "g" fnValue = some (postFn "g") := by kernel_rfl

theorem finished (strict : Bool) (p : Program) :
    evaluate strict p = some (post strict p) := by
  cases p with
  | ordinary left right =>
    exact (order_invariant strict left right _).mpr (created_iff.mp ordinary_installed)
  | dormant n => exact dormant_installed
  | blockVar n => rw [single_var];rfl
  | branch fallback =>
    cases strict with
    | true => exact (strict_switch fallback).1
    | false => exact (web_switch (fallback := fallback)).mpr (EvalGlobal.write_iff.mp legacy_installed)

def expected (strict : Bool) : Program → Option Descriptor
  | .blockVar _ => some (data .undef)
  | .branch _ => if strict then none else some (data fnValue)
  | _ => some (data fnValue)

def own (s : ScriptState) (x : String) := s.globals.own (key x)

def leaked (p : Program) :=
  match p with
  | .ordinary _ _ | .blockVar _ => ["x","g"]
  | .dormant _ => ["f","g"]
  | .branch _ => ["x","f"]

def expectedResult (strict : Bool) : Program → Scalar
  | .branch _ => .undef
  | _ => if strict then .text (ascii "use strict") else .undef

structure Trace (strict : Bool) (p : Program) : Prop where
  evaluated : evaluate strict p = some (post strict p)
  installed : own (post strict p) p.name = expected strict p
  absent : ∀ x ∈ leaked p, own (post strict p) x = none
  output : result strict p = expectedResult strict p

theorem trace (strict : Bool) (p : Program) : Trace strict p := by
  refine ⟨finished strict p,?_,?_,?_⟩
  · cases p <;> cases strict <;> rfl
  · cases p <;> intro x mem <;>
      simp only [leaked,List.mem_cons,List.not_mem_nil,or_false] at mem <;>
      rcases mem with rfl | rfl <;> cases strict <;> rfl
  · cases p <;> cases strict <;> rfl

theorem dormant_local (strict : Bool) (n : Nat) :
    collapse (vars (n+1)) = some .variableDecl ∧
      own (post strict (.dormant n)) "f" = none ∧ Pair "x" (post strict (.dormant n)) :=
  ⟨duplicates n,rfl,(fresh_pair "x").2.2⟩

theorem switched (strict fallback : Bool) :
    chooseCases (.bool true) [clause fallback] = [clause fallback] ∧
    Pair "g" (post strict (.branch fallback)) ∧
    own (post strict (.branch fallback)) "g" =
      if strict then none else some (data fnValue) := by
  refine ⟨selected fallback,?_,(trace strict (.branch fallback)).installed⟩
  cases strict <;> exact (fresh_pair "g").2.2

end JsProof.Test262.BlockRedeclare
