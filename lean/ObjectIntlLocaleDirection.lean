import ObjectIntlInfoRecords

/-!
Project ECMA-402 §§15.3.9, 15.3.21 and 15.5.14 to the observed script and direction fields. The result of likely-subtag addition can be an error. A complete match has a script. When no script is present, both paths agree for arbitrary such data, including complete lookup failure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleDirection
open Options (ascii field)
open Values (Text)

structure Tag where
  language : String
  writing : Option String := none
  region : Option String := none
  deriving Repr, Lean.ToExpr, DecidableEq

def suffix : Option String → String
  | none => ""
  | some s => "-" ++ s

def Tag.name (t : Tag) := t.language ++ suffix t.writing ++ suffix t.region
def Tag.raw (t : Tag) := ascii t.name

structure Maximal where
  language : String
  writing : String
  region : String
  deriving Repr, Lean.ToExpr, DecidableEq

def Maximal.tag (m : Maximal) : Tag := ⟨m.language,some m.writing,some m.region⟩

structure Data where
  add : Tag → Option Maximal
  rtl : String → Option Bool

def maximize (d : Data) (t : Tag) :=
  match d.add t with
  | some m => m.tag
  | none => t

def direction (d : Data) (t : Tag) : Option Bool :=
  match t.writing with
  | some s => d.rtl s
  | none => (d.add t).bind fun m => d.rtl m.writing

theorem explicit {t s} (given : Tag.writing t = some s) (d : Data) :
    direction d t = d.rtl s := by rw [direction,given]

theorem missing {t} (absent : Tag.writing t = none) (d : Data) :
    direction d t = direction d (maximize d t) ∧
    ((maximize d t).writing = none → direction d t = none) := by
  cases choice : d.add t with
  | none =>
    have same : maximize d t = t := by rw [maximize,choice]
    rw [same]
    exact ⟨rfl,fun _ => by rw [direction,absent,choice];rfl⟩
  | some m =>
    rw [maximize,choice]
    exact ⟨by rw [direction,absent,choice];rfl,fun bad => by cases bad⟩

def Tag.accepted (t : Tag) := Strings.allowed t.raw && !Language.rejected t.raw

variable {S : Type}

structure Prepared (t : Tag) (proto : ObjectId) (h : Heap S) : Prop where
  fresh : h.node h.nodes.length = none
  installed : (Info.allocated proto h).2.node h.nodes.length = some { prototype := some proto }
  entered : ∀ ops codec err k, LocaleEntry.run ops codec (.tag (Locales.text t.raw))
    (Info.allocated proto h).2 err k =
    k t.raw (Info.allocated proto h).2.nodes.length ((Info.allocated proto h).2.allocate {}).2
  branded : ∀ old, initialized (register old h.nodes.length .locale)
    Service.locale.name (.object h.nodes.length) = true

theorem prepared {t} (ready : Tag.accepted t = true) (p) (h : Heap S) : Prepared t p h := by
  rw [Tag.accepted,Bool.and_eq_true,Bool.not_eq_true'] at ready
  refine ⟨h.allocate_fresh {prototype:=some p},h.node_allocate _,?_,fun _ => initialized_here ..⟩
  intro ops codec err k
  have text : codec.asText (Locales.text t.raw) = some (.normal t.raw) := by
    change (if Strings.allowed t.raw then some (Completion.normal t.raw) else none) = _
    rw [ready.1]; rfl
  rw [LocaleEntry.run]
  dsimp only [LocaleEntry.Request.subject, LocaleEntry.Request.args,List.headD]
  rw [text]
  dsimp only [Bind.bind, Option.bind, LocaleEntry.Request.options,LocaleEntry.prepare,Outcome.bind]
  rw [ready.2]
  rfl

def read (d : Data) (t : Tag) (slots : Slots) (i p : ObjectId) (h : Heap S) :=
  enter slots Service.locale.name (.object i) [] h fun _ _ u =>
    let (j,v) := u.allocate (Info.textObject p (direction d t))
    some (.normal j,v)

structure Result (d : Data) (t : Tag) (h : Heap S) (p : ObjectId) : Prop where
  allocation : Info.TextResult h p (direction d t)
  called : ∀ slots i, slots i Service.locale.name = true →
    read d t slots i p h =
    some (.normal h.nodes.length,(h.allocate (Info.textObject p (direction d t))).2)
  value : ∀ call,
    let u := (h.allocate (Info.textObject p (direction d t))).2
    Get call u h.nodes.length (field "direction") (.object h.nodes.length) 1
      (.normal (Info.directionValue (direction d t)),u)

theorem observed (d t) (h : Heap S) (p : ObjectId) : Result d t h p := by
  have made := Info.text_result h p (direction d t)
  refine ⟨made,?_,made.observed⟩
  intro slots i active
  rw [read,accepts active]; rfl

end JsProof.Objects.Intl.LocaleDirection
