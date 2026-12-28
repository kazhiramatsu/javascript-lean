import Test262ReflectAbruptTerms
import ObjectReflectOrdinary

/-! Reuse the descriptor script's expression and statement evaluators
for setup and observations. Reflect calls get their own dispatch.
Function metadata, host bindings, arrays and Proxy targets are outside
this profile. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectData
open Objects
open DescriptorScripts (Store Statement)
open Objects.Reflection (Method)
open Values (Text)

abbrev DataTerm := DescriptorScripts.Expr

inductive Support where
  | base | property | compare
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Use where
  | discard | declare (name : String) | assign (name : String) | compare (expected : DataTerm)
  deriving Repr, Lean.ToExpr

inductive Command where
  | setup (s : Statement)
  | invoke (use : Use) (method : Method) (args : List DataTerm)
  | own (target key expected : DataTerm)
  | freeze (name : String)
  | keys (name : String) (expected : List Text)
  deriving Repr, Lean.ToExpr

def nameOK (x : String) :=
  DescriptorScripts.localName x && x != "arguments" && x != "eval"

def atom : DataTerm → Bool
  | .name x => nameOK x
  | .scalar (.constant _) | .symbol => true
  | _ => false

def routine : DescriptorScripts.Body → Bool
  | .empty | .constant (.constant _) => true
  | .observe "this" _ => true
  | _ => false

def memberValue : DataTerm → Bool
  | .closure b => routine b
  | e => atom e

def literal : DataTerm → Bool
  | .literal => true
  | .field prior k e => DescriptorScripts.ordinaryName k && memberValue e && literal prior
  | _ => false

def value : DataTerm → Bool
  | .apply .create proto (.scalar (.constant .undef)) (.scalar (.constant .undef)) =>
    literal proto || atom proto
  | .apply .descriptor target key (.scalar (.constant .undef)) => atom target && atom key
  | .apply .extensible target (.scalar (.constant .undef)) (.scalar (.constant .undef)) =>
    atom target
  | .member (.apply .descriptor target key (.scalar (.constant .undef))) k =>
    atom target && atom key && atom k
  | .member base k => atom base && atom k
  | e => literal e || memberValue e

def setupOK : Statement → Bool
  | .declare name none => nameOK name
  | .declare name (some e) | .assign name e => nameOK name && value e
  | .act (.write target key rhs) => atom target && atom key && memberValue rhs
  | .act (.evaluate (.apply (.define false) target key attrs)) =>
    atom target && atom key && literal attrs
  | .act (.evaluate (.apply .prevent target _ _)) => atom target
  | .same false a b => value a && value b
  | .verify a k fields false => atom a && atom k && literal fields
  | _ => false

def reserve (h : Store) : Command → Store
  | .setup s => DescriptorScripts.declared h s
  | .invoke (.declare name) .. => DescriptorScripts.reserve h name
  | _ => h

def initial (p : List Command) := p.foldl reserve DescriptorScripts.fresh

def called : Command → Bool
  | .invoke .. => true
  | _ => false

def observation : Command → Bool
  | .invoke (.compare _) .. | .own .. | .keys .. => true
  | .setup s => DescriptorScripts.observes s
  | _ => false

end JsProof.Test262.ReflectData
