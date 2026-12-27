import Test262LiveRun

/-!
ECMA-262 §10.4.6, Module Namespace Exotic Objects.
Unknown inputs are distinct from successful and abrupt completions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNamespace
open Values

open ModuleLive

-- Only the well-known toStringTag Symbol occurs among the own keys.
-- A fresh Symbol is represented by its disjointness from that key.
-- This classification is never used to compare two Symbols.
inductive Key where
  | name (x : String)
  | tag | iterator | fresh
  deriving Repr, DecidableEq

structure Descriptor where
  value : V
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, DecidableEq

def exported (v : V) : Descriptor := ⟨v,true,true,false⟩
def tag : Descriptor := ⟨string "Module",false,false,false⟩

abbrev Outcome := Except Runtime.Error

def yes {α} (a : α) : Option (Outcome α) := some (.ok a)
def abrupt {α} (e : Runtime.Error) : Option (Outcome α) := some (.error e)

def chain {α β} (r : Option (Outcome α)) (f : α → Option (Outcome β)) : Option (Outcome β) := do
  match ← r with
  | .ok a => f a
  | .error e => abrupt e

-- Namespace [[HasProperty]] and [[Delete]] do not observe the
-- initialization state. [[GetOwnProperty]] needs the current value.
def has (db : Modules.Table) (owner : String) : Key → Option Bool
  | .name x => hasExport db owner x
  | .tag => some true
  | .fresh | .iterator => some false

def own (db : Modules.Table) (s : Env) (owner : String) : Key → Option (Outcome (Option Descriptor))
  | .name x => do
    match ← ModuleLive.lookup db owner x with
    | .found address =>
      match ← localRead s address with
      | .value value => yes (some (exported value))
      | .raised e => abrupt e
    | .absent | .ambiguous => yes none
  | .tag => yes (some tag)
  | .fresh | .iterator => yes none

def read (db : Modules.Table) (s : Env) (owner : String) : Key → Option (Outcome V)
  | .name x => do
    match ← readExport db s owner x with
    | .value v => yes v
    | .raised e => abrupt e
  | .tag => yes tag.value
  | .fresh | .iterator => yes undef

def strictResult (strict success : Bool) : Option (Outcome V) :=
  if strict && !success then abrupt .typeError else yes (.scalar (.flag success))

def remove (db : Modules.Table) (owner : String) (key : Key) (strict : Bool) : Option (Outcome V) := do
  let present ← has db owner key
  strictResult strict (!present)

-- [[Set]] rejects every key, even for a different receiver, an
-- uninitialized binding, or a write of the existing value.
def set (_owner : String) (_key : Key) (_value : V) (strict : Bool) : Option (Outcome V) :=
  strictResult strict false

def extensible (_owner : String) : Bool := false
def prototype (_owner : String) : V := .scalar .null
def preventExtensions (_owner : String) : Bool := true

def setPrototype (owner : String) (strict nullProto : Bool) : Option (Outcome V) :=
  if strict then
    if nullProto then yes (.space owner) else abrupt .typeError
  else yes (.scalar (.flag nullProto))

-- ToPropertyDescriptor is performed before this operation. The parser
-- constructs requests only with mutually compatible fields.
structure Change where
  value : Option V := none
  writable : Option Bool := none
  enumerable : Option Bool := none
  configurable : Option Bool := none
  accessor : Bool := false
  deriving Repr, DecidableEq

def compatible (d : Descriptor) (c : Change) : Bool :=
  !c.accessor && (c.writable.getD d.writable == d.writable) &&
    (c.enumerable.getD d.enumerable == d.enumerable) &&
    (c.configurable.getD d.configurable == d.configurable) &&
    (match c.value with | some v => V.same v d.value | none => true)

def defineProperty (db : Modules.Table) (s : Env) (owner : String)
    (key : Key) (c : Change) : Option (Outcome Bool) :=
  chain (own db s owner key) fun current =>
    match current with
    | none => yes (extensible owner)
    | some d => yes (compatible d c)

end JsProof.Test262.ModuleNamespace
