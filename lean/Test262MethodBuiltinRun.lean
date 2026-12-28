import Test262MethodBuiltinScope

/-!
Use the method branch of TemporalBuiltin with a global-object root.
Its two method-path constructors and tag proof are independent of the
name of the root. Its Temporal whitelist is not used. Check the method
registry, optional typeof and tag, Function.prototype identity and
the selected own-descriptor observation in the same resulting heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.MethodBuiltin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii)
open TemporalBuiltin (Target Paths Parents ValueSlot PrototypeSlot)
open IntrinsicOwn (HasSlot slot Reads Published)
open IntrinsicType (Callability)
open TopLevel (Env)

def Last.accept : Last → Bool
  | .descriptor => true
  | .own b => !b

def verify (modern : Bool) (p : Program) : Bool :=
  decide (p.site.modern = modern) && decide (p.alias = false ∨ p.site = .parse) &&
    decide (p.kind.getD (ascii "function") = ascii "function") &&
    decide (p.tag.getD (ascii "[object Function]") = ascii "[object Function]") &&
    p.functionParent && p.last.accept

def Matches (modern : Bool) (p : Program) : Prop :=
  p.site.modern = modern ∧ (p.alias = false ∨ p.site = .parse) ∧
    p.kind.getD (ascii "function") = ascii "function" ∧
    p.tag.getD (ascii "[object Function]") = ascii "[object Function]" ∧
    p.functionParent = true ∧ p.last.accept = true

theorem verify_iff {modern p} : verify modern p = true ↔ Matches modern p := by
  unfold verify Matches
  repeat rw [Bool.and_eq_true]
  repeat rw [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩
    exact ⟨a,b,c,d,e,f⟩
  · rintro ⟨a,b,c,d,e,f⟩
    exact ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩

variable {S : Type} {h t : Heap S} {gl i : ObjectId} {ids : Parents} {calls : Callability}
  {p : Program} {modern strict : Bool}

def Last.check (h : Heap S) (calls : Callability) (i : ObjectId) : Last → Prop
  | .descriptor => ∀ proto, IntrinsicOwn.getOwnDescriptor h i proto (key "prototype") =
      some (.normal .undef,h)
  | .own b => TemporalBuiltin.Last h calls i (.own b)

structure Observed (h : Heap S) (calls : Callability) (ids : Parents)
    (gl i : ObjectId) (p : Program) : Prop where
  isExtensible : IntrinsicIntegrity.API.extensible.exec Integrity.ordinary h (.object i) =
    some (.normal (flag true),h)
  kind : IntrinsicType.typeOf calls (.object i) =
    .primitive (.text (p.kind.getD (ascii "function")))
  display : ∀ r call, Tagging.run (TemporalBuiltin.operations r call calls) h (.object i) =
    some (.normal (.primitive (.text (p.tag.getD (ascii "[object Function]")))),h)
  lookup : ∃ fn, Reads h gl (key "Function") (.object fn) ∧
    Reads h fn (key "prototype") (.object ids.function)
  parent : ∀ r, Lineage.objectGet r h (.object i) =
    some (.normal (.object (ids.pick p.functionParent)),h)
  prototype : p.last.check h calls i

theorem observed (ok : Matches modern p) (live : Live h calls ids gl i p.site) :
    Observed h calls ids gl i p := by
  obtain ⟨_,_,kind,display,parent,last⟩ := ok
  obtain ⟨o,node,ext,proto,_,absent⟩ := live.intrinsic.subject
  obtain ⟨fn,root,found⟩ := live.parent
  refine ⟨IntrinsicIntegrity.Open.executed ⟨o,node,ext⟩ .extensible,?_,?_,
    ⟨fn,root.read,found.read⟩,?_,?_⟩
  · rw [kind,IntrinsicType.typeOf,live.intrinsic.callable];rfl
  · intro r call
    rw [display]
    exact TemporalBuiltin.display_run live.intrinsic r call
  · intro r
    rw [Lineage.object_agrees,parent]
    exact Lineage.direct_iff.mpr ⟨o,node,by rw [proto];rfl⟩
  · cases e : p.last with
    | descriptor => exact fun _ => IntrinsicOwn.missing node absent
    | own b =>
      rw [e] at last
      exact TemporalBuiltin.last (q:=.own b) live.intrinsic last

def Executed (strict : Bool) (h t : Heap S) (calls : Callability) (ids : Parents)
    (gl i : ObjectId) (p : Program) : Prop :=
  TemporalBuiltin.Resolved strict h gl i p.site.target ∧ Assigned h t gl i p ∧
    TemporalBuiltin.Resolved strict t gl i p.site.target ∧ Observed t calls ids gl i p

def Verified (modern strict : Bool) (p : Program) : Prop :=
  Matches modern p ∧
  (∃ m ∈ p.site.table, m.owner = p.site.ownerPath ∧ m.key = p.site.name) ∧
  ∀ (S : Type) (h : Heap S) calls ids gl i,
    Live h calls ids gl i p.site → Declared h gl p → ∃ t, Executed strict h t calls ids gl i p

theorem verified (strict : Bool) (ok : verify modern p = true) : Verified modern strict p := by
  have m := verify_iff.mp ok
  refine ⟨m,method _,?_⟩
  intro S h calls ids gl i live d
  obtain ⟨t,written,ready⟩ := initialize_alias d live
  exact ⟨t,TemporalBuiltin.resolved strict live.intrinsic.paths,written,
    TemporalBuiltin.resolved strict ready.intrinsic.paths,observed m ready⟩
end JsProof.Test262.MethodBuiltin
