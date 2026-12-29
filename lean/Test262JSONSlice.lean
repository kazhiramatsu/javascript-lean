import Test262JSONValue
import ObjectJSONContext

/-! Recover a parse node's original UTF-16 units from the scanner's
input and unconsumed suffix. Number rendering and string re-encoding
are never used to construct context.source. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONSlice
open Objects
open Values (Text Datum)
open GeneratorMeta (V)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)
open JSONGrammar (token trim)

abbrev Edges := List (Text × Nat)

def refFor (k : Text) : Edges → Option Nat
  | [] => none
  | (key,i)::tail => if key = k then some i else refFor k tail

structure Node where
  value : V
  source : Text
  children : Edges := []

def Node.record (node : Node) : Reviver.Record :=
  ⟨node.value,node.source,fun k => refFor k node.children⟩

def cut (text rest : Text) : Option Text := do
  let raw := text.take (text.length - rest.length)
  guard (decide (text = raw ++ rest))
  return raw

theorem exact_cut {text tail raw} (ok : cut text tail = some raw) :
    text = raw ++ tail := by
  unfold cut at ok
  obtain ⟨_,test,ok⟩ := bind_some_iff.mp ok
  cases ok
  exact of_decide_eq_true (acceptedGuard test)

def scalar (text : Text) : Option (Node × Text) := do
  let (.scalar a,rest) ← token (trim text) | none
  let d ← a.eval
  let source ← cut (trim text) rest
  return (⟨.primitive d,source,[]⟩,rest)

inductive Atom (text : Text) : Node → Text → Prop where
  | consumed (scanned : token (trim text) = some (.scalar a,tail))
      (value : JSONGrammar.Evaluated a d) (spelling : trim text = raw ++ tail) :
      Atom text ⟨.primitive d,raw,[]⟩ tail

theorem consumed {text node rest} (ok : scalar text = some (node,rest)) :
    Atom text node rest := by
  unfold scalar at ok
  obtain ⟨⟨t,tail⟩,scan,ok⟩ := bind_some_iff.mp ok
  cases t with
  | scalar a =>
    obtain ⟨d,value,ok⟩ := bind_some_iff.mp ok
    obtain ⟨source,spelling,ok⟩ := bind_some_iff.mp ok
    cases ok
    exact .consumed scan (JSONGrammar.evaluated value) (exact_cut spelling)
  | _ => cases ok

theorem root {text node rest} (part : Atom text node rest) (done : trim rest = [])
    (grammar : JSONGrammar.Valid text) :
    JSONGrammar.Parsed text (.normal node.value ModuleJSON.Data.initial) ∧
      ∀ table, (Reviver.Edition.es2026 table (some node.record)).context node.value =
        some ⟨some node.source⟩ := by
  cases part with
  | consumed scan meaning eq =>
    exact ⟨.normal grammar (.atom scan done meaning),
      fun table => Reviver.original_primitive table _ _ rfl⟩

end JsProof.Test262.JSONSlice
