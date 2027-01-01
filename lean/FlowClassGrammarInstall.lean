import FlowClassGrammarLayout
import FlowSeries

/-!
Initialization runs after binding the class. The constructor and the
prototype must be fresh with respect to the heap before linking. Recheck
both directions of every link after all declarations are installed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.GrammarFlow
open Values Objects ClassFlow Grammar
open Flow (Runs)
open Flow.Effect (Implements)

variable {d : Declaration} {h t old : Store} {ds es : List Declaration}

def checkBound (d : Declaration) : ProgramStep Unit :=
  fetch (fun h => lookup d.name h.extra.classes) fun c =>
  fetch (fun h => h.node c.ctor) fun ctor =>
  fetch (fun h => h.node c.proto) fun proto =>
  Flow.ObjectEffect.require (decide (c.ctor ≠ c.proto ∧
    ctor.own prototypeKey = some (.data (.object c.proto) false false false) ∧
    proto.own constructorKey = some (.data (.object c.ctor) true false true)))

theorem bound_iff : Runs machine (checkBound d) h () t ↔ d.Bound h ∧ h = t := by
  rw [checkBound,fetch,Runs.read_iff,choose_iff]
  constructor
  · rintro ⟨c,found,run⟩
    rw [fetch,Runs.read_iff,choose_iff] at run
    obtain ⟨ctor,left,run⟩ := run
    rw [fetch,Runs.read_iff,choose_iff] at run
    obtain ⟨proto,right,ok⟩ := run
    obtain ⟨links,rfl⟩ := Flow.ObjectEffect.require_iff.mp ok
    exact ⟨⟨c,ctor,proto,found,left,right,of_decide_eq_true links⟩,rfl⟩
  · rintro ⟨⟨c,ctor,proto,found,left,right,links⟩,rfl⟩
    exact ⟨c,found,.read (choose_iff.mpr ⟨ctor,left,.read (choose_iff.mpr
      ⟨proto,right,Flow.ObjectEffect.require_iff.mpr ⟨decide_eq_true links,rfl⟩⟩)⟩)⟩

def fresh (old : Store) (d : Declaration) : ProgramStep Unit :=
  fetch (fun h => lookup d.name h.extra.classes) fun c =>
  Flow.ObjectEffect.require ((lookup d.name old.extra.classes).isNone &&
    (old.node c.ctor).isNone && (old.node c.proto).isNone)

theorem fresh_iff : Runs machine (fresh old d) h () t ↔ d.Fresh old h ∧ h = t := by
  rw [fresh,fetch,Runs.read_iff,choose_iff]
  constructor
  · rintro ⟨c,found,run⟩
    obtain ⟨ok,rfl⟩ := Flow.ObjectEffect.require_iff.mp run
    rw [Bool.and_eq_true,Bool.and_eq_true] at ok
    exact ⟨⟨c,found,Option.isNone_iff_eq_none.mp ok.1.1,
      Option.isNone_iff_eq_none.mp ok.1.2,Option.isNone_iff_eq_none.mp ok.2⟩,rfl⟩
  · rintro ⟨⟨c,found,name,ctor,proto⟩,rfl⟩
    refine ⟨c,found,Flow.ObjectEffect.require_iff.mpr ⟨?_,rfl⟩⟩
    rw [name,ctor,proto]; rfl

def initStatic (d : Declaration) (l : Layout) : ProgramStep Unit :=
  .read fun h => .write (bindClass d l h)
    (Flow.ObjectEffect.normal (layer 1 l.ctor l.perClass) .done)

theorem init_static {l : Layout} :
    Runs machine (initStatic d l) h () t ↔
      initLayer (applyCode 1) l.ctor (bindClass d l h) l.perClass = some (.normal (),t) := by
  rw [initStatic,Runs.read_iff,Runs.write_iff,Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨⟨⟩,_,ran,last⟩; cases last; exact (layer_iff 1 _ _).mp ran
  · exact fun ran => ⟨(),_,(layer_iff 1 _ _).mpr ran,.done⟩

def install (d : Declaration) : ProgramStep Unit :=
  .read fun old =>
  (connect none).bind fun layout =>
  (installEntries layout d.entries).bind fun final =>
  (initStatic d final).bind fun _ =>
  (checkBound d).bind fun _ => fresh old d

theorem install_iff : Runs machine (install d) h () t ↔ Evaluated h d t := by
  rw [install,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,links,tail⟩
    obtain ⟨_,_,placed,tail⟩ := Runs.bind_iff.mp tail
    obtain ⟨⟨⟩,_,created,tail⟩ := Runs.bind_iff.mp tail
    obtain ⟨⟨⟩,_,bound,fresh⟩ := Runs.bind_iff.mp tail
    obtain ⟨both,rfl⟩ := bound_iff.mp bound
    obtain ⟨new,rfl⟩ := fresh_iff.mp fresh
    exact ⟨_,_,_,_,(connect_iff none).mp links,placed_iff.mp placed,
      init_static.mp created,both,new⟩
  · rintro ⟨_,_,_,_,links,placed,created,bound,fresh⟩
    exact ⟨_,_,(connect_iff none).mpr links,Runs.bind_iff.mpr
      ⟨_,_,placed_iff.mpr placed,Runs.bind_iff.mpr
        ⟨(),_,init_static.mpr created,Runs.bind_iff.mpr
          ⟨(),_,bound_iff.mpr ⟨bound,rfl⟩,fresh_iff.mpr ⟨fresh,rfl⟩⟩⟩⟩⟩

def load (ds : List Declaration) := Flow.Series.compile install ds

theorem load_iff : Runs machine (load ds) h () t ↔ Loaded h ds t := by
  induction ds generalizing h with
  | nil =>
    rw [load,Flow.Series.empty]
    exact ⟨fun eq => eq ▸ .done,fun ok => by cases ok; rfl⟩
  | cons d ds ih =>
    rw [load,Flow.Series.cons]
    constructor
    · rintro ⟨_,first,rest⟩
      exact .next (install_iff.mp first) (ih.mp rest)
    · intro all
      cases all with
      | next a b => exact ⟨_,install_iff.mpr a,ih.mpr b⟩

theorem load_append : Runs machine (load (ds ++ es)) h () t ↔
    ∃ mid, Runs machine (load ds) h () mid ∧ Runs machine (load es) mid () t :=
  Flow.Series.append

def inspect (ds : List Declaration) := Flow.Series.compile checkBound ds

theorem inspect_iff :
    Runs machine (inspect ds) h () t ↔ (∀ d, d ∈ ds → d.Bound h) ∧ h = t := by
  induction ds with
  | nil =>
    rw [inspect,Flow.Series.empty]
    exact ⟨fun eq => ⟨fun d mem => (by cases mem),eq⟩,And.right⟩
  | cons d ds ih =>
    rw [inspect,Flow.Series.cons]
    constructor
    · rintro ⟨_,first,tail⟩
      obtain ⟨bound,rfl⟩ := bound_iff.mp first
      obtain ⟨rest,rfl⟩ := ih.mp tail
      refine ⟨?_,rfl⟩
      intro e mem
      cases mem with
      | head => exact bound
      | tail _ member => exact rest e member
    · rintro ⟨all,rfl⟩
      exact ⟨h,bound_iff.mpr ⟨all _ (.head _),rfl⟩,
        ih.mpr ⟨fun e member => all e (.tail _ member),rfl⟩⟩

end JsProof.Test262.Classes.GrammarFlow
