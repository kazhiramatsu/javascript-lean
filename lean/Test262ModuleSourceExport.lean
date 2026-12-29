import Test262ModuleSourceBindingRead

/-!
The host supplies a source object once per resolved module identity.
Link diagnostics from an engine cannot change the positive theorem.
The bounded checker supplies a derivation with a unique result at all
successful fuel bounds. No filename appears in the grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSourceBinding
open Modules (File Resolution Resolves)
open ModuleSourceRealm (moduleObject)
open GeneratorMeta (ascii)

def Graph.isDouble : Graph → Bool
  | .single .. => false
  | .double .. => true

def Forwarder.Matches (f : Forwarder) (i : Importer) :=
  f.specifier = reserved ∧ f.alias = i.field

def Graph.Closed (i : Importer) : Graph → Prop
  | .single name f => i.owner = name ∧ f.Matches i
  | .double name g x a y b => i.owner = name ∧ g.left = x ∧ g.right = y ∧
    a.Matches i ∧ b.Matches i

instance (i : Importer) (g : Graph) : Decidable (Graph.Closed i g) := by
  cases g <;> unfold Graph.Closed Forwarder.Matches <;> infer_instance

def Forwarder.record (f : Forwarder) : Modules.Source :=
  .valid (forwarded f.specifier f.alias f.alias)

def Graph.database (g : Graph) : Modules.Table :=
  let host := (reserved, Modules.Source.valid sourceRecord)
  match g with
  | .single name f => [(name,f.record),host]
  | .double name hub x a y b =>
    [(name,.valid (ModuleLive.record [.star {name:=hub.left},.star {name:=hub.right}])),
      (x,a.record),(y,b.record),host]

def Program.goal (p : Program) : Modules.Goal :=
  .query [] ⟨p.importer.owner,p.importer.field⟩

def Program.resolve (p : Program) :=
  ModuleLive.resolve p.graph.database p.importer.owner p.importer.field

def unique (files : List File) : Bool :=
  Modules.distinct (files.map File.name) &&
    files.all fun f => Modules.fileFormat f.name == some .javascript

def check (stars : Bool) (files : List File) : Bool :=
  match Read.decode files with
  | none => false
  | some p =>
    unique files && decide (p.graph.isDouble = stars) && decide (Graph.Closed p.importer p.graph) &&
      decide (p.importer.expected = ascii "object") &&
      decide (p.resolve = some (.found (location reserved)))

structure Verified (stars : Bool) (files : List File) (p : Program) : Prop where
  parsed : Read.Reads files p
  names : unique files = true
  shape : p.graph.isDouble = stars
  linked : Graph.Closed p.importer p.graph
  resolved : Resolves p.graph.database p.goal (.found (location reserved))
  unambiguous : ∀ r, Resolves p.graph.database p.goal r → r = .found (location reserved)
  expected : p.importer.expected = ascii "object"
  received : ∀ (load : Loader) id, load reserved = some id →
    observe load p.importer.owner (location reserved) p.importer.access =
      some (.immutable (.object id))
  instanceCheck : Branded (.object moduleObject)

def Pass (stars : Bool) (files : List File) : Prop := ∃ p, Verified stars files p

theorem Verified.no_collision {stars files p} (h : Verified stars files p) :
    ¬ Resolves p.graph.database p.goal .ambiguous := by
  intro hit
  cases h.unambiguous _ hit

theorem sound {stars files} (h : check stars files = true) : Pass stars files := by
  unfold check at h
  split at h
  next => contradiction
  next p read =>
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨names,shape⟩,closed⟩,expected⟩,found⟩ := h
    have result : Resolves p.graph.database p.goal (.found (location reserved)) :=
      Modules.resolve_sound found
    exact ⟨p,Read.decoded read,names,shape,closed,result,fun _ r => r.unique result,
      expected,fun _ _ hit => present hit _ _,instanceOf⟩

end JsProof.Test262.ModuleSourceBinding
