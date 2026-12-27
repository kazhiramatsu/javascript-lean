import Test262ClassPrivateSharedTitle

/-!
The helper checks both own and inherited visibility with an ordinary
string key. Constructor assertions compare function identities obtained
by direct private access, a prototype getter and an immediately invoked
arrow with lexical this. The arrow has no observable allocation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateShared
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open ClassPrivateMembers (observe Observed observe_iff)
open FunctionMetadata (ascii)
open CompoundPrivate (applyCode)

def hasProp (h : World) (i : ObjectId) (want : Bool) :=
  ClassPrivateMembers.check h i ⟨.own,.flag want⟩ &&
  ClassPrivateMembers.check h i ⟨.has,.flag want⟩

def Visibility (h : World) (i : ObjectId) (want : Bool) :=
  Observed h i ClassPrivateMembers.name .own (.primitive (.flag want)) ∧
  Observed h i ClassPrivateMembers.name .has (.primitive (.flag want))

def select (inside : Bool) (site : Site) (h : World) (i : ObjectId) :=
  if inside then direct h (site.addr i) else via h i (key "ref")

def Selected (inside : Bool) (site : Site) (h : World) (i : ObjectId) :=
  if inside then Direct h (site.addr i) (.object site.fn)
  else Via h i (key "ref") (.object site.fn)

def callable (h : World) (id : ObjectId) :=
  (Classes.lookup id h.extra.functions).isSome ||
    (Classes.lookup id h.extra.generators).isSome

def Callable (h : World) (id : ObjectId) :=
  (∃ code, Classes.lookup id h.extra.functions = some code) ∨
    (∃ code, Classes.lookup id h.extra.generators = some code)

def inspect (s : Script) (site : Site) (h : World) (i : ObjectId) :=
  hasProp h i s.ownThis && callable h site.fn &&
    decide (s.typeName = .text (ascii "function")) &&
    decide (direct h (site.addr i) = some (.object site.fn)) &&
    decide (via h i (key "ref") = some (.object site.fn))

def Inspected (s : Script) (site : Site) (h : World) (i : ObjectId) :=
  Visibility h i s.ownThis ∧ Callable h site.fn ∧ s.typeName = .text (ascii "function") ∧
    Direct h (site.addr i) (.object site.fn) ∧ Via h i (key "ref") (.object site.fn)

variable {s : Script} {site : Site} {h : World} {i : ObjectId} {inside want : Bool}

theorem visibility_iff : hasProp h i want = true ↔ Visibility h i want := by
  rw [hasProp,Bool.and_eq_true]
  constructor
  · rintro ⟨own,has⟩
    exact ⟨observe_iff.mp (of_decide_eq_true own),observe_iff.mp (of_decide_eq_true has)⟩
  · rintro ⟨own,has⟩
    exact ⟨decide_eq_true (observe_iff.mpr own),decide_eq_true (observe_iff.mpr has)⟩

theorem select_iff :
    select inside site h i = some (.object site.fn) ↔ Selected inside site h i := by
  cases inside
  · exact via_iff
  · exact direct_iff

theorem callable_iff : callable h i = true ↔ Callable h i := by
  have success {A : Type} (v : Option A) : v.isSome = true ↔ ∃ a, v = some a := by
    cases v with
    | none =>
      constructor
      · intro bad;cases bad
      · rintro ⟨_,bad⟩;cases bad
    | some a => exact ⟨fun _ => ⟨a,rfl⟩,fun _ => rfl⟩
  rw [callable,Bool.or_eq_true,success,success]
  exact Iff.rfl

theorem inspect_iff : inspect s site h i = true ↔ Inspected s site h i := by
  simp only [inspect,Bool.and_eq_true,visibility_iff,callable_iff,decide_eq_true_eq,
    direct_iff,via_iff,Inspected,and_assoc]

def arrowThis (lexical : ObjectId) (_callThis : V) := lexical

theorem Inspected.aliased (ok : Inspected s site h i) (other : Calls Memory) :
    Classes.findSlot h (site.addr i) = some (.method site.fn) ∧
    Get (dispatch other) h i (key "ref") (.object i) h.nodes.length
      (.normal (.object site.fn),h) ∧
    (∀ (caller : V), CompoundPrivate.read h (site.addr (arrowThis i caller)) = some (.normal (.object site.fn),h)) :=
  ⟨ok.2.2.2.1.method,ok.2.2.2.2.get other,fun _ => ok.2.2.2.1.read⟩
end JsProof.Test262.ClassPrivateShared
