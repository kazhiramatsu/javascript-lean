import Test262ModulePayloadSyntax

/-!
Static requests carry the module type as part of their identity. A
text request for the entry's own URL reads that very source as data.
The linker uses its existing single-default synthetic record, with an
internal owner distinct from the URL of the source-text entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModulePayload
open Modules (File)

inductive Input where
  | text (source : String)
  | bytes (data : List UInt8)
  deriving Repr

structure Program where
  root : String
  entry : Entry
  input : Input
  deriving Repr

namespace Read

def data : Kind → String → Option Input
  | .text,source => some (.text source)
  | .bytes,source => do return .bytes (← Hex.read (bytes source))

inductive Supplies : Kind → String → Input → Prop where
  | text : Supplies .text s (.text s)
  | bytes : Hex.Encodes (bytes s) xs → Supplies .bytes s (.bytes xs)

theorem supplies {k src v} (ok : data k src = some v) : Supplies k src v := by
  cases k with
  | text => cases ok; exact .text
  | bytes =>
    obtain ⟨xs,h,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    cases ok
    exact .bytes (Hex.decoded h)

def load (k : Kind) (root : File) (e : Entry) : List File → Option Input
  | [] => if k = .text ∧ e.target = root.name then some (.text root.source) else none
  | [f] => if e.target = f.name ∧ f.name ≠ root.name then data k f.source else none
  | _ => none

inductive Loads (root : File) (e : Entry) : Kind → List File → Input → Prop where
  | self : e.target = root.name → Loads root e .text [] (.text root.source)
  | other : e.target = f.name → f.name ≠ root.name → Supplies k f.source v →
      Loads root e k [f] v

theorem loaded {k root e fs v} (ok : load k root e fs = some v) :
    Loads root e k fs v := by
  match fs with
  | [] =>
    by_cases eq : k = .text ∧ e.target = root.name
    · rw [load,ite_eq_left eq] at ok
      cases ok
      rw [eq.1]
      exact .self eq.2
    · rw [load,ite_eq_right eq] at ok; contradiction
  | [f] =>
    by_cases eq : e.target = f.name ∧ f.name ≠ root.name
    · rw [load,ite_eq_left eq] at ok
      exact .other eq.1 eq.2 (supplies ok)
    · rw [load,ite_eq_right eq] at ok; contradiction
  | _ :: _ :: _ => cases ok

def decode (k : Kind) : List File → Option Program
  | [] => none
  | root::fs => do
    let e ← parse k root.source
    let v ← load k root e fs
    return ⟨root.name,e,v⟩

inductive Reads (k : Kind) : List File → Program → Prop where
  | root : Parsed k f.source e → Loads f e k fs v →
      Reads k (f::fs) ⟨f.name,e,v⟩

theorem decoded {k fs p} (ok : decode k fs = some p) : Reads k fs p := by
  cases fs with
  | nil => cases ok
  | cons root rest =>
    rw [decode] at ok
    obtain ⟨e,first,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨v,second,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    cases ok
    exact .root (parsed first) (loaded second)

theorem Reads.self {k f p} (ok : Reads k [f] p) :
    k = .text ∧ p.entry.target = f.name ∧ p.input = Input.text f.source := by
  cases ok with
  | root _ step =>
    cases step with
    | self eq => exact ⟨rfl,eq,rfl⟩

end Read

def Input.kind : Input → Kind
  | .text _ => .text
  | .bytes _ => .bytes

structure Key where
  url : String
  typeTag : Option Kind
  deriving Repr, DecidableEq

def Program.entryKey (p : Program) : Key := ⟨p.root,none⟩
def Program.dataKey (p : Program) : Key := ⟨p.entry.target,some p.input.kind⟩

theorem separate (p : Program) : p.entryKey ≠ p.dataKey := by
  intro equal
  have clash : none = some p.input.kind := congrArg Key.typeTag equal
  cases clash

-- A graph has just one synthetic member. Resolve its typed identity
-- to a private name after the URL and input type have been checked.
def Kind.owner : Kind → String
  | .text => "*text*"
  | .bytes => "*bytes*"

def Program.owner (p : Program) := p.input.kind.owner

def Entry.importKind (e : Entry) : Modules.ImportKind :=
  match e.checks with
  | .text (some _) _ => .namespaceObject e.localName
  | _ => .named "default" e.localName

def Program.record (p : Program) :=
  Modules.record [.request {name := p.owner} p.entry.importKind]

def synthetic := Modules.JSON.synthetic

def Program.database (p : Program) : Modules.Table :=
  [(p.root,.valid p.record),(p.owner,.valid synthetic)]

def Program.goal (p : Program) : Modules.Goal := .query [] ⟨p.owner,"default"⟩
def Program.target (p : Program) : Modules.Resolution := .found ⟨p.owner,"*default*"⟩

theorem single_export : synthetic.exports.map Modules.Export.name = ["default"] := rfl
theorem distinct : Kind.text.owner ≠ Kind.bytes.owner := by decide

end JsProof.Test262.ModulePayload
