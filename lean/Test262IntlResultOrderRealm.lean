import ObjectIntlResultInput
import ObjectIntlResolveOrder
import ObjectIntlCanonicalDense
import Test262IntlConstructionFacts
import Test262Reflexivity

/-!
Constructors in the existing fresh realm. Explicit arguments are a
dense empty locale array and a plain data object. Absent options are
prepared in a fresh object with a null prototype. All relevant Get sites
are detached from user code, so nothing here inspects host locale data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlResultOrder
open Values Objects


open Objects.Intl
open Objects.Intl.ResultTable (Form)
open IntlConstruction (calls root ctor proto initial ops)
open Options.Record (table)
abbrev Store := Objects.Heap Unit
namespace Scene

def empty := ArrayCallback.Dense.buffer (some 0) []
def args (f : Form) : List Objects.Value :=
  if f.fields.isEmpty then [] else [.object 11,.object 12]

def frame (f : Form) : Store :=
  let r := initial f.service
  if f.fields.isEmpty then r else ((r.allocate empty).2.allocate (table f.options)).2

def localeArg (f : Form) : Objects.Value := if f.fields.isEmpty then .undef else .object 11
def optionArg (f : Form) : Objects.Value := if f.fields.isEmpty then .undef else .object 12
def allocation (f : Form) := (frame f).allocate (ConstructorRealm.instanceObject proto)
def ready (f : Form) : ObjectId × Store :=
  if f.fields.isEmpty then (allocation f).2.allocate {} else (12,(allocation f).2)

def indexOps := Canonical.plain calls Options.Range.ops 0 0
def legacySlots (f : Form) := register (fun _ _ => false) (allocation f).1 f.service
def ordinary : Object := {properties:=[GeneratorMeta.hidden "toString" (.object 9) true]}

theorem selected (f : Form) : IntlConstruction.Selected f.service (frame f) := by
  apply IntlConstruction.selected
  cases f <;> kernel_rfl

theorem allocate (f : Form) :
    instanceAt (ops (frame f)) (fun _ => proto) ctor (frame f) =
      some (.normal (allocation f).1,(allocation f).2) := by
  have chosen := selected f
  have got : Get (ops (frame f)).calls (frame f) ctor ConstructorRealm.protoKey (.object ctor)
      (ops (frame f)).fuel (.normal (.object proto),frame f) := chosen.prototype
  rw [instanceAt,ConstructorRealm.own_object got]
  rfl

theorem canonical (f : Form) :
    Canonical.collectInput indexOps (allocation f).2 (localeArg f) =
      some (.normal [],(allocation f).2) := by
  rw [localeArg]
  split
  · rfl
  next explicit =>
    have node : (allocation f).2.node 11 = some empty := by
      rw [allocation,frame,ite_eq_right explicit]
      cases f <;> rfl
    exact Canonical.dense (raw:=[]) (proto:=some 0) calls Options.Range.ops node (by decide) rfl

theorem accepted (f : Form) (box : Assign.Ops Unit) :
    (Options.Site.mk f.service false).prepare box (allocation f).2 (optionArg f) =
      some ⟨.normal (ready f).1,(ready f).2,[]⟩ := by
  cases f <;> rfl

theorem native (f : Form) (A : Type) (next : Resolve.Continue Unit A) :
    Allocate.begin f.service ctor (some ctor) (args f) (frame f)
      (Allocate.ordinary (ops (frame f))) (ops (frame f)) (fun _ => proto)
      (fun i _ => Resolve.start f.service indexOps (localeArg f) (optionArg f) next i) =
    next (allocation f).1 [] (optionArg f) (allocation f).2 := by
  rw [Allocate.begin,invoked,Allocate.ordinary_agrees,allocate]
  change Resolve.start _ _ _ _ _ _ _ = _
  rw [Resolve.start,canonical]
  cases f <;> rfl

def safe (k : String) := decide (ordinary.own (Options.field k) = none)

theorem clean (s : Service) : (Options.names s).all safe = true := by
  cases s <;> kernel_rfl

theorem supplied (f : Form) (explicit : f.fields.isEmpty ≠ true) :
    (ready f).2.node (ready f).1 = some (table f.options) ∧ (ready f).2.node 0 = some ordinary := by
  rw [ready,ite_eq_right explicit,allocation,frame,ite_eq_right explicit]
  cases f <;> exact ⟨rfl,rfl⟩

theorem looked (f : Form) (k : String) (mem : k ∈ Options.names f.service) :
    Get calls (ready f).2 (ready f).1 (Options.field k) (.object (ready f).1) 2
      (.normal (Options.Record.read f.options k),(ready f).2) := by
  by_cases absent : f.fields.isEmpty = true
  · have no : f.options = [] := by
      rw [Form.options,List.isEmpty_iff.mp absent]; rfl
    rw [ready,ite_eq_left absent,no]
    exact ⟨none,.missing (Heap.node_allocate _ {}) rfl rfl,.absent⟩
  obtain ⟨node,parent⟩ := supplied f absent
  have cleanKey : ordinary.own (Options.field k) = none :=
    of_decide_eq_true ((Values.checked_all _ _).mp (clean _) k mem)
  have property := Options.Record.own f.options (Options.field k)
  rw [Options.Record.read]
  cases v : Options.Record.lookup (Options.field k) f.options with
  | none =>
    rw [v] at property
    exact ⟨none,.parent node property (Options.Record.parent _) (.missing parent cleanKey rfl),.absent⟩
  | some value =>
    rw [v] at property
    exact ⟨some ⟨_,.fresh value⟩,.own node property,.data⟩

theorem branded (f : Form) : legacySlots f (allocation f).1 f.service.name = true :=
  initialized_here (fun _ _ => false) (allocation f).1 f.service

end Scene
end JsProof.Test262.IntlResultOrder
