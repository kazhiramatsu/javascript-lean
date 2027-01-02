import JModelIsolatedRead
import FlowForInWalk
import Test262ForInScopeProbes

/-!
Enumerate a fresh or supplied receiver using the ordinary cursor. A
single-name client accepts exactly one emitted key. No property value
enters the key comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ForInNames
open Test262
open Objects.ForIn (still)
open GeneratorMeta (Store)
open Values (Text)
open ForOf.Lexical (Atom)
open IsolatedRead

def dormant : Flow.ForInLoop.Actions Unit := fun _ => .done ()

theorem still_eq : Flow.ForInLoop.Models dormant still := fun _ _ => rfl

def scan (h : Store) (n : Nat) : Job (List Text × Store) :=
  sub h (Flow.ForInLoop.walk dormant n (Objects.ForIn.start 0))

theorem scanned (h : Store) (n : Nat) : extract (scan h n) =
    Objects.ForIn.run still n h (Objects.ForIn.start 0) := by
  rw [scan,box,Flow.ForInLoop.walk_effect still_eq]

def keys (h : Store) (n : Nat) : Job (List Text) := (scan h n).bind fun p => .done p.1

theorem enumerated (h : Store) (n : Nat) : extract (keys h n) = ForInScope.enumerate h n := by
  rw [keys,link,scanned,ForInScope.enumerate]
  cases Objects.ForIn.run still n h (Objects.ForIn.start 0) <;> rfl

def single (k : Text) (v : Atom) : Job (List Text) := keys (ForInScope.single k v) 4

theorem single_eq (k : Text) (v : Atom) : extract (single k v) = ForInScope.singleton k v :=
  enumerated _ _

def one (k : Text) (v : Atom) : Job Text :=
  (single k v).bind fun
    | [name] => .done name
    | _ => .blocked "expected exactly one emitted name"

theorem one_eq (k : Text) (v : Atom) : extract (one k v) = some k := by
  rw [one,link,single_eq,ForInScope.sole]
  rfl

end JsProof.JSCert.Registered.ForInNames
