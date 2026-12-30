import ObjectIntlConstruction
import ObjectArraySearchWindow

/-!
ECMA-402 (2026) §§19.3.3 and 19.5.1–2. An ordinary Segments object
stores its input string in UTF-16 and its originating Segmenter.
Containing rejects a bad receiver before converting an index. Only
in-range indices can invoke implementation-dependent boundary logic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Segments
open Values
open ArraySearch (Offset truncate)

structure Source where
  instanceId : ObjectId
  text : Text

abbrev Storage := ObjectId → Option Source
def stored (atId : ObjectId) (s : Source) : Storage := fun i => if i = atId then some s else none

def brand (slots : Storage) : Value → Option Source
  | .object i => slots i
  | _ => none

variable {S : Type}
abbrev ToText (S : Type) := Heap S → Value → Option (Outcome S Text)
abbrev ToNumber (S : Type) := Heap S → Value → Option (Outcome S Number)
abbrev Boundary (S : Type) := Source → Nat → Heap S → Option (Outcome S Value)

def make (proto : ObjectId) (i : ObjectId) (s : Text) (h : Heap S) :=
  let (id,t) := h.allocate { prototype:=some proto }
  ((.object id : Value),t,stored id ⟨i,s⟩)

def segment (proto : ObjectId) (brands : Slots) (self input : Value) (h : Heap S)
    (convert : ToText S) :=
  enter brands Service.segmenter.name self [input] h fun i _ t =>
    Outcome.after (convert t input) fun s u =>
      let (v,l,slots) := make proto i s u
      some (.normal (v,slots),l)

theorem created {s : Text} {brands : Slots} {input : Value} {h u : Heap S}
    {convert : ToText S} {i : ObjectId} (proto : ObjectId)
    (ok : brands i Service.segmenter.name = true) (converted : convert h input = some (.normal s,u)) :
    let (v,l,slots) := make proto i s u
    segment proto brands (.object i) input h convert = some (.normal (v,slots),l) ∧
      l.node u.nodes.length = some {prototype:=some proto} ∧
      brand slots v = some ⟨i,s⟩ := by
  refine ⟨?_,u.node_allocate _,?_⟩
  · rw [segment,enter,ok]
    change Outcome.after (convert h input) _ = _
    rw [converted]; rfl
  · change stored u.nodes.length _ u.nodes.length = _
    rw [stored,ite_eq_left rfl]

def within (n : Nat) : Offset → Option Nat
  | .natural index => if index < n then some index else none
  | _ => none

theorem bounded {n : Nat} {off : Offset} {i : Nat} :
    within n off = some i ↔ off = .natural i ∧ i < n := by
  cases off with
  | natural k =>
    rw [within]
    split
    · rename_i h
      constructor
      · intro eq;cases eq;exact ⟨rfl,h⟩
      · rintro ⟨eq,_⟩;cases eq;rfl
    · rename_i h
      constructor
      · intro eq;cases eq
      · rintro ⟨eq,ok⟩;cases eq;exact (h ok).elim
  | _ =>
    constructor
    · intro eq;cases eq
    · rintro ⟨eq,_⟩;cases eq

def containing (slots : Storage) (self index : Value) (h : Heap S)
    (convert : ToNumber S) (locate : Boundary S) : Option (Outcome S Value) :=
  match brand slots self with
  | none => some (.typeError,h)
  | some input =>
    Outcome.after (convert h index) fun n t =>
      match within input.text.length (truncate n) with
      | none => some (Completion.normal Value.undef,t)
      | some i => locate input i t

variable {slots : Storage} {self index : Value} {h t : Heap S} {convert : ToNumber S} {input : Source}

theorem unbranded (bad : brand slots self = none) (index : Value) (h : Heap S)
    (convert : ToNumber S) (locate : Boundary S) :
    containing slots self index h convert locate = some (.typeError,h) := by
  rw [containing,bad]

theorem invalid (ok : brand slots self = some input) (err : convert h index = some (.typeError,t))
    (locate : Boundary S) : containing slots self index h convert locate = some (.typeError,t) := by
  rw [containing,ok,err]; rfl

theorem outside {n} (ok : brand slots self = some input)
    (got : convert h index = some (.normal n,t)) (miss : within input.text.length (truncate n) = none)
    (locate : Boundary S) :
    containing slots self index h convert locate = some (Completion.normal Value.undef,t) := by
  rw [containing,ok,got]
  change (match within input.text.length (truncate n) with
    | none => some (Completion.normal Value.undef,t)
    | some i => locate input i t) = _
  rw [miss]

theorem inside {n i} (ok : brand slots self = some input)
    (got : convert h index = some (.normal n,t))
    (whole : truncate n = .natural i) (bound : i < input.text.length)
    (locate : Boundary S) : containing slots self index h convert locate = locate input i t := by
  rw [containing,ok,got]
  change (match within input.text.length (truncate n) with
    | none => some (Completion.normal Value.undef,t)
    | some j => locate input j t) = _
  rw [bounded.mpr ⟨whole,bound⟩]


end JsProof.Objects.Intl.Segments
