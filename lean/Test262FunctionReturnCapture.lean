import Test262FunctionReturnWorld

/-!
A helper retains the enclosing declaration's identity even if the same name exists in an older environment. The final callee reads its own arguments on a fresh activation, never those of either enclosing call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionReturn
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open FunctionNew (ordinary base dataAt Form)
open Values (Text)

namespace Capture

open FunctionNew

def inner (strict : Bool) (outer : Env) : Closure := ⟨.identity,strict,outer⟩

def helper (strict : Bool) (outer : Env) (j : ObjectId) : Closure :=
  ⟨.closed "__GUNC",strict,("__GUNC",.object j)::outer⟩

def make (h : World) (strict nested : Bool) (outer : Env) : ObjectId × World :=
  let (j,t) := declare h "__GUNC" (inner strict outer)
  if nested then declare t "__HUNC" (helper strict outer j) else (j,t)

def select (h : World) (i : ObjectId) (nested : Bool) : Option ObjectId :=
  if nested then do
    let .object j ← invoke h i [] | none
    pure j
  else pure i

def evaluate (h : World) (strict nested : Bool) (outer : Env) (v : V) : Option V := do
  let (i,t) := make h strict nested outer
  let j ← select t i nested
  invoke t j [v]

theorem resolved (strict outer j) :
    (helper strict outer j).run [] =
      some (.object j,enter strict [] [] (("__GUNC",.object j)::outer)) := rfl

theorem later (h : World) (strict : Bool) (outer : Env) :
    let (j,t) := declare h "__GUNC" (inner strict outer)
    let (i,u) := declare t "__HUNC" (helper strict outer j)
    i ≠ j ∧ invoke u i [] = some (.object j) ∧ bodyAt j u.extra.functions = some (inner strict outer) := by
  let j := (declare h "__GUNC" (inner strict outer)).1
  let t := (declare h "__GUNC" (inner strict outer)).2
  let c := helper strict outer j
  let i := (declare t "__HUNC" c).1
  have iEq : i = t.nodes.length + 1 := (pair t "__HUNC" c.code.names.length).1
  have longer : j < t.nodes.length := by
    change j < (_ ++ [ordinaryFunction _ _ _]).length
    rw [List.length_append]
    exact Nat.lt_succ_self _
  have distinct : j ≠ i := Nat.ne_of_lt (iEq.symm ▸ Nat.lt_trans longer (Nat.lt_succ_self _))
  exact ⟨Ne.symm distinct,direct (fresh_body t "__HUNC" c).1 (resolved ..),
    (existing_body t "__HUNC" c j distinct).trans (fresh_body h "__GUNC" _).1⟩

theorem identity (strict nested outer v h) :
    evaluate h strict nested outer v = some v := by
  let t := (declare h "__GUNC" (inner strict outer)).2
  let j := (declare h "__GUNC" (inner strict outer)).1
  cases nested with
  | false =>
    exact direct (fresh_body h "__GUNC" (inner strict outer)).1 (read_argument strict outer v [])
  | true =>
    let pair := declare t "__HUNC" (helper strict outer j)
    obtain ⟨_,selected,stored⟩ := later h strict outer
    have first : select pair.2 pair.1 true = some j := repack selected rfl
    exact repack first (direct stored (read_argument strict outer v []))

end Capture

end JsProof.Test262.FunctionReturn
