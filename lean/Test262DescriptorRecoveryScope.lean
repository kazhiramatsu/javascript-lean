import Test262DescriptorRecoveryResume

/-! Static ordinary names, escaped arguments objects and arrays. The
formals of an IIFE are unreachable after return. Only the ordinary
indexed projection of its actual arguments can be queried. Accessors
use the shared Script closure semantics. A recovery script must enter
at least one catch and make an observation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorRecovery
open DescriptorScripts (Statement Action Body ordinaryName freshField)
open Assignments (ascii)
abbrev Term := DescriptorScripts.Expr

def readable (name : Values.Text) :=
  ordinaryName name && (name == ascii "length" || freshField name) &&
    !(["callee","caller","prototype","arguments","name"].any (fun s => name == ascii s))

def key : Term → Bool
  | .scalar (.constant (.text name)) => readable name
  | .scalar (.constant (.whole false n)) => n < 4294967295
  | _ => false

def closure : Body → Bool
  | .empty | .constant _ | .read _ | .write _ => true
  | .observe x k | .store x k => x != "this" && readable k
  | _ => false

def value : Term → Bool
  | .scalar _ | .name _ | .call _ => true
  | .member (.name _) k | .apply .own (.name _) k _ |
    .apply .descriptor (.name _) k _ => key k
  | .negative x | .typeOf x => value x
  | .equal _ l r | .logicalAnd l r => value l && value r
  | _ => false

def attributes : Term → Bool
  | .literal => true
  | .field prev k v =>
    DescriptorScripts.ordinaryName k && attributes prev && match v with
      | .scalar _ | .name _ => true
      | .closure b => closure b
      | _ => false
  | _ => false

def plural : Term → Bool
  | .literal => true
  | .field prev k v => readable k && plural prev && attributes v
  | _ => false

def definition : Action → Bool
  | .evaluate (.apply (.define false) (.name _) k attrs) => key k && attributes attrs
  | .evaluate (.apply .defineMany (.name _) bag _) => plural bag
  | _ => false

def allowed : Statement → Bool
  | .declare _ none | .declare _ (some .literal) | .declare _ (some (.array _))
  | .declare _ (some (.actuals _)) | .assign _ (.actuals _) => true
  | .declare _ (some (.closure b)) => closure b
  | .declare _ (some v) | .check v => value v
  | .act (.write (.name _) k v) => key k && value v
  | .act a => definition a
  | .same _ x y => value x && value y
  | .probe .equal (.name _) k v none => key k && value v
  | .probe (.writable _) (.name _) k (.scalar (.constant .undef)) none => key k
  | .probe (.writable _) (.name _) k other none => key k && key other
  | .verify (.name _) k expected _ => key k && attributes expected
  | _ => false

def valid : Block → Bool
  | .plain s => allowed s
  | .attempt actions c => !actions.isEmpty && actions.all definition &&
      c.before.all allowed && c.after.all allowed

def handles : Block → Bool
  | .attempt .. => true
  | _ => false

def observes : Block → Bool
  | .plain s => DescriptorScripts.observes s
  | .attempt _ c => c.before.any DescriptorScripts.observes ||
    c.after.any DescriptorScripts.observes

def safe (p : List Block) := p.any handles && p.all valid

theorem guarded {p} (ok : safe p = true) :
    p.any handles = true ∧ p.all valid = true := Bool.and_eq_true_iff.mp ok

theorem restricted :
    readable (ascii "callee") = false ∧ readable (ascii "caller") = false ∧
    readable (ascii "__proto__") = false ∧ readable (ascii "constructor") = false :=
  ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.DescriptorRecovery
