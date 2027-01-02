import FlowBlockRedeclareCreate

/-!
Literal selector evaluation has no user effects in this grammar.
Keep the entire selected suffix. Allocation precedes selection, and
only evaluation of the chosen declaration publishes the fresh lexical
function into a legacy global in a non-strict Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockRedeclareComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open GeneratorMeta (V key)
open BlockRedeclare (ScriptState fnValue data post own expected leaked expectedResult clause)
open Completions (Scalar)
open Completions.Flow (Clause)
variable {s t u : ScriptState} {strict fallback : Bool} {x : String}
  {p : BlockRedeclare.Program} {v : Scalar}

open Completions.Flow (fromKey chooseCases)
variable {A : Type}

def suffix (name : Option Scalar) :
    List (Clause A) → Code ScriptState (List (Clause A))
  | [] => .done []
  | x :: xs => .read fun _ => if x.1 = name then .done (x :: xs) else suffix name xs

theorem suffix_eq (name : Option Scalar) (xs : List (Clause A)) (s) :
    effect (suffix name xs) s = some (fromKey name xs,s) := by
  induction xs with
  | nil => rfl
  | cons item xs ih =>
    rw [suffix,effect,fromKey]
    by_cases found : item.1 = name
    · rw [ite_eq_left found,ite_eq_left found];rfl
    · rw [ite_eq_right found,ite_eq_right found];exact ih

def choose (value : Scalar) (xs : List (Clause A)) : Code ScriptState (List (Clause A)) :=
  (suffix (some value) xs).bind fun
  | [] => suffix none xs
  | x :: tail => .done (x :: tail)

theorem choose_eq (value : Scalar) (xs : List (Clause A)) (s) :
    effect (choose value xs) s = some (chooseCases value xs,s) := by
  rw [choose,sequence,suffix_eq,chooseCases]
  cases fromKey (some value) xs with
  | nil => exact suffix_eq none xs s
  | cons => rfl

def switchBody (strict fallback : Bool) : Code ScriptState Unit :=
  (allocate "g").bind fun addr =>
    (choose (.bool true) [clause fallback]).bind fun
    | [(_,name)] => if strict then .done () else EvalGlobalComposition.write name (.object addr)
    | _ => .blocked "a single declaration must be reached"

theorem body_eq (strict fallback s) :
    store (switchBody strict fallback) s =
      if strict then some (BlockRedeclare.allocate s "g") else
        EvalGlobal.write (BlockRedeclare.allocate s "g") "g"
          (.object (FunctionNew.ordinary s.functions.heap "g" 0).1) := by
  rw [switchBody,store_continue (allocate_eq ..),store_continue (choose_eq ..),
    BlockRedeclare.selected]
  cases strict with
  | true => rfl
  | false => exact EvalGlobalComposition.write_eq ..

def switch (strict fallback : Bool) : Code ScriptState Unit :=
  (if strict then .done () else EvalGlobalComposition.declare "g" false).bind fun _ =>
    switchBody strict fallback

theorem switch_eq (strict fallback) :
    store (switch strict fallback) origin = BlockRedeclare.executeSwitch strict fallback := by
  rw [switch,store_then]
  cases strict with
  | true =>
    rw [(BlockRedeclare.strict_switch fallback).1]
    exact body_eq true fallback origin
  | false =>
    change (store (EvalGlobalComposition.declare "g" false) origin >>= _) = _
    rw [EvalGlobalComposition.declare_eq]
    change (BlockRedeclare.variableState "g" >>= _) = _
    rw [BlockRedeclare.alias_ready]
    have known := (BlockRedeclare.web_switch (fallback := fallback)).mpr
      (EvalGlobal.write_iff.mp BlockRedeclare.legacy_installed)
    rw [known]
    exact (body_eq false fallback BlockRedeclare.legacy).trans BlockRedeclare.legacy_installed

theorem published :
    Trace (switch false fallback) origin () t ↔
      EvalGlobal.Written (BlockRedeclare.allocate BlockRedeclare.legacy "g") "g" fnValue t := by
  rw [Trace,store_trace,switch_eq,BlockRedeclare.web_switch]

theorem lexical (fallback) :
    Trace (switch true fallback) origin () (BlockRedeclare.allocate origin "g") ∧
      (BlockRedeclare.allocate origin "g").globals.own (key "g") = none := by
  rw [Trace,store_trace,switch_eq];exact BlockRedeclare.strict_switch fallback

end JsProof.Test262.BlockRedeclareComposition
