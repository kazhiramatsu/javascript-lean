import Test262StringEvalVarCall
import ObjectToDescriptor
import Test262Number

/-!
Direct eval at script top level with no intervening declarative bindings. The global projection adds isNaN so that the callee can be read before its argument. The decoded inner source passes a separate parser and a permission check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorEval
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open JsProof.Objects.Strings
open StringScripts (World getter proto)
open StringEvalVar (Argument Permission evaluate Input Created)
open StringCreation (realm)
open Assignments (ascii)
open PrimitiveHome (key)

def initial : World :=
  let global := StringEvalVar.global.put (key "isNaN") (BoxedBrand.link 38)
  let h := StringEvalVar.start.setNode 36 global
  {h with nodes := h.nodes ++ [proto 34]}

def source : Text := ascii "var x"

def enabled (s : Text) : Bool := decide (s = source)

def read (h : World) (name : String) := StringMutation.read h 36 (key name)

theorem globals :
    Get getter initial 36 (key "undefined") (.object 36) 3 (.normal .undef,initial) ∧
    Get getter initial 36 (key "eval") (.object 36) 3 (.normal (.object 37),initial) ∧
    Get getter initial 36 (key "isNaN") (.object 36) 3 (.normal (.object 38),initial) ∧
    (initial.node 36).bind (fun o => o.own (key "x")) = none :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩

def declared : World :=
  let global := StringEvalVar.global.put (key "isNaN") (BoxedBrand.link 38)
  initial.setNode 36 (global.put (key "x") (.fresh .undef))

def final (strict : Bool) : World := if strict then initial else declared

theorem parsed_inner : StringEvalVar.Parsed source "x" := StringEvalVar.parsed rfl

theorem introduction : Created initial "x" declared := StringEvalVar.created rfl

theorem separate : declared ≠ initial :=
  (StringEvalVar.contrast (n := "x") (h := initial) (u := declared) rfl).2

theorem direct {allow : Permission} (ok : allow source = true) (strict : Bool) :
    evaluate allow strict (.script source) initial = some (.undef,final strict) := by
  change StringEvalVar.direct allow strict source initial = _
  rw [StringEvalVar.permitted ok]
  cases strict <;> rfl

theorem retained (strict : Bool) : Input strict initial (.script source) (final strict) :=
  (StringEvalVar.input (direct (allow := enabled) rfl strict)).2

inductive Method where
  | append | logical | plus
  deriving Repr, Lean.ToExpr

def prepare (m : Method) (h : World) : Option World :=
  match m with
  | .logical | .append => some h
  | .plus => do
    let (v,t) ← read h "isNaN"
    guard (v = .object 38)
    pure t

inductive Prepared (h : World) : Method → World → Prop where
  | append : Prepared h .append h
  | logical : Prepared h .logical h
  | plus : Get getter h 36 (key "isNaN") (.object 36) 3 (.normal (.object 38),t) →
      Prepared h .plus t

theorem prepared (m : Method) : Prepared initial m initial := by
  cases m
  · exact .append
  · exact .logical
  · exact .plus globals.2.2.1

theorem ready (m : Method) : prepare m initial = some initial := by cases m <;> rfl

end JsProof.Test262.OperatorEval
