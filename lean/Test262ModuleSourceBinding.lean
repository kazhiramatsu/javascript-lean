import Test262LiveSyntax
import Test262ModuleSourceRealm
import ObjectLineage

/-!
Source Phase Imports, ResolveExport and InitializeEnvironment. The
private binding name identifies a host module's source, independently
of local aliases or the module that forwards it. Resolve stars with
the ordinary linker. Its cycle checks never inspect the host payload.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSourceBinding
open Objects
open GeneratorMeta (V str key)
open ModuleSourceRealm
open Modules (Binding Resolution Table Resolves)

def sourceKey := "*source*"
def reserved := "<module source>"
def location (name : String) : Binding := ⟨name,sourceKey⟩

theorem distinct_namespace : sourceKey ≠ ModuleLive.namespaceKey := by decide

-- Private keys cannot be reached by spelling an admitted local name.
theorem hidden {name : String} (ok : Realm.available name = true) : name ≠ sourceKey := by
  intro eq
  subst name
  cases ok

def sourceRecord : Modules.Record :=
  {locals := [sourceKey],exports := [⟨sourceKey,.own sourceKey⟩]}

def forwarded (name alias publicName : String) : Modules.Record :=
  let entry : Modules.Request := {name}
  -- This projects only the resolution edges. A source dependency
  -- participates in loading but not in the evaluation schedule.
  ModuleLive.record [.request entry (.named sourceKey alias),.publish alias publicName]

theorem target (name alias publicName : String) :
    (forwarded name alias publicName).exports =
      [⟨ModuleLive.namespaceKey,.own ModuleLive.namespaceKey⟩,
        ⟨publicName,.forward {name} sourceKey⟩] := by
  simp [forwarded,ModuleLive.record,ModuleLive.project,ModuleLive.sourceOf,
    Modules.record,Modules.incorporate]

theorem same_source (host : String) :
    Modules.merge (.found (location host)) (.found (location host)) =
      .found (location host) := Modules.same_binding _

theorem distinct_sources {x y : String} (h : x ≠ y) :
    Modules.merge (.found (location x)) (.found (location y)) = .ambiguous := by
  apply Modules.collision
  intro e
  exact h (congrArg Binding.owner e)

theorem distinct_kind (x : String) :
    Modules.merge (.found (location x)) (.found ⟨x,ModuleLive.namespaceKey⟩) = .ambiguous := by
  apply Modules.collision
  intro e
  exact distinct_namespace (congrArg Binding.localName e)

-- Any number of star branches giving the very same result agree.
theorem agree (db : Table) (seen : List Modules.Query) (name host : String)
    (rs : List Modules.Request) (ne : rs ≠ []) (every : ∀ r ∈ rs,
      Resolves db (.query seen ⟨r.name,name⟩) (.found (location host))) :
    Resolves db (.stars seen name rs) (.found (location host)) := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    have first := every r (.head _)
    have step : Modules.select db (.stars seen name (r :: rs)) =
        some (.combine (.query seen ⟨r.name,name⟩) (.stars seen name rs)) := rfl
    cases rs with
    | nil =>
      have last : Resolves db (.stars seen name []) .absent := .answer rfl
      exact .combine step first last
    | cons x xs =>
      have last := ih (by simp) fun s m => every s (.tail _ m)
      have both := Resolves.combine step first last
      rw [same_source] at both
      exact both

-- A named import receives an initialized immutable cell. A namespace
-- access asks the resolved module for the very same source at read time.
inductive Access where
  | named (localName : String)
  | space (localName : String)
  deriving Repr, DecidableEq

inductive Cell where
  | immutable (v : V)
  | namespaceObject (owner : String)
  | syntaxError
  deriving Repr, DecidableEq

abbrev Loader := String → Option ObjectId

def sourceValue (load : Loader) (name : String) :=
  match load name with
  | some id => Cell.immutable (.object id)
  | none => Cell.syntaxError

def bindImport (load : Loader) (owner : String) (b : Binding) : Access → Option Cell
  | .named _ => if b.localName = sourceKey then some (sourceValue load b.owner) else none
  | .space _ => some (.namespaceObject owner)

def read (load : Loader) (owner : String) (b : Binding) : Cell → Option Cell
  | .namespaceObject moduleName =>
    if moduleName = owner ∧ b.localName = sourceKey then some (sourceValue load b.owner) else none
  | c => some c

def observe (load : Loader) (owner : String) (b : Binding) (a : Access) : Option Cell :=
  (bindImport load owner b a).bind (read load owner b)

theorem source_read (load : Loader) (owner host : String) (a : Access) :
    observe load owner (location host) a = some (sourceValue load host) := by
  cases a <;> cases h : load host <;> simp [observe,bindImport,read,location,sourceValue,h]

theorem present {load : Loader} {host id} (h : load host = some id) (owner : String) (a : Access) :
    observe load owner (location host) a = some (.immutable (.object id)) := by
  rw [source_read,sourceValue,h]

theorem absent {load : Loader} {host} (h : load host = none) (owner x : String) :
    bindImport load owner (location host) (.named x) = some .syntaxError := by
  simp [bindImport,location,sourceValue,h]

structure Branded (v : V) : Prop where
  identity : v = .object moduleObject
  tag : className v = str "WebAssembly.Module"
  ordinary : callable moduleObject = false
  constructor : callable abstractCtor = true
  prototype : Get call realm abstractCtor (key "prototype") (.object abstractCtor) 1
     (.normal (.object abstractProto),realm)
  chain : Objects.Reach realm moduleObject abstractProto
  concrete : Parent moduleObject wasmProto ∧ Parent wasmProto abstractProto

theorem instanceOf : Branded (.object moduleObject) :=
  ⟨rfl,rfl,rfl,rfl,get_iff.mpr rfl,
    (Lineage.contains_iff (h:=realm) (i:=moduleObject) (j:=abstractProto) (b:=true) rfl).mp rfl,
    inheritance.2.2.2.2,inheritance.2.2.2.1⟩

end JsProof.Test262.ModuleSourceBinding
