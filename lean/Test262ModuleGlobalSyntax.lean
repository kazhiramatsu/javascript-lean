import Test262LiveRun
import Test262GlobalNames

/-!
Host-facing effects in strict Source Text Modules.
ECMA-262 (2025) §§9.1.1.5, 10.2.1.2, 16.2.1.6, 20.2.1.1.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleGlobal
open Values

open ModuleLive

-- The helper is supplied to the entry and all its imports. The dynamic
-- calls are restricted to the ordinary non-strict body "return this;".
inductive Source where
  | helper | functionCall | functionNew
  deriving DecidableEq, Repr

inductive Receiver where
  | direct (source : Source)
  | alias (name : String)
  deriving DecidableEq, Repr

inductive Payload where
  | literal (d : Datum)
  | append (text : Text)
  | callback (name : String) (d : Datum)
  deriving DecidableEq, Repr

inductive Check where
  | absent
  | same (d : Datum)
  | falsy
  | strict (d : Datum)
  deriving DecidableEq, Repr

inductive Action where
  | core (cmd : Cmd)
  | capture (x : String) (via : Source)
  | write (base : Receiver) (key : String) (rhs : Payload)
  | test (base : Receiver) (key : String) (how : Check)
  | call (base : Receiver) (key : String)
  deriving DecidableEq, Repr

-- Link and schedule exactly the declarations, imports and exports in
-- the source. Capturing the global object happens at evaluation time.
def Action.project : Action → Cmd
  | .core cmd => cmd
  | .capture x _ => .declaration x (.variable none)
  | _ => .empty

structure Unit where
  name : String
  code : List Action
  deriving DecidableEq, Repr

def Unit.project (u : Unit) : UnitSource := ⟨u.name,u.code.map Action.project⟩

def external (x : String) : Bool :=
  ["Function","Object","fnGlobalObject","__globalObject","Error"].contains x

def unshadowed : Cmd → Bool
  | .declaration x _ | .request _ (.named _ x) | .request _ (.namespaceObject x) =>
    !(external x)
  | _ => true

-- Fresh writable properties are disjoint from the existing own and
-- inherited names, the Test262 harness, and the two helper bindings.
def fresh (x : String) : Bool := Realm.scriptIdentifier x && !external x

-- Own-property tests stop before prototype lookup. Ordinary reads
-- and writes never use this exception to the fresh-name restriction.
def inherited (x : String) : Bool :=
  ["__proto__","constructor","toString","hasOwnProperty","valueOf"].contains x

def allowedCheck (x : String) : Check → Bool
  | .absent => fresh x || inherited x
  | _ => fresh x

theorem fresh_safe {x} (h : fresh x = true) :
    Realm.scriptNames.contains x = false ∧ external x = false := by
  obtain ⟨ok,safe⟩ := Bool.and_eq_true_iff.mp h
  rw [Bool.not_eq_true'] at safe
  exact ⟨Realm.not_global ok,safe⟩

end JsProof.Test262.ModuleGlobal
