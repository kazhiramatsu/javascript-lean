import ObjectRegExpReplaceScan

/-! Separate operand coercion from rendering. Get flags and then
ToString run on the heap produced by replacement conversion. Renderers
receive the collected identities in source order and the heap reached
after the final exec. A miss returns the input without a renderer call. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpReplace
open Values (Text)
open RegExpMatches (Ops request)
open Outcome (after Follows Then)

inductive Mode where
  | function (v : Value)
  | template (s : Text)

abbrev Renderer (S : Type) :=
  Mode → Text → ObjectId → List ObjectId → Heap S → Option (Outcome S Text)

variable {S : Type} {ops : Ops S} {h : Heap S} {render : Renderer S} {s : Text}

def callable (ops : Ops S) := ops.exec.strings.conversion.callable

def prepare (ops : Ops S) (h : Heap S) (replacement : Value) : Option (Outcome S Mode) :=
  if callable ops h replacement then some (.normal (.function replacement),h)
  else after (Strings.toText ops.exec.strings h replacement)
    fun t u => some (.normal (.template t),u)

def Prepared (ops : Ops S) (h : Heap S) (replacement : Value) (out : Outcome S Mode) :=
  if callable ops h replacement then (Completion.normal (.function replacement),h) = out
  else Follows (Strings.Coerced ops.exec.strings h replacement .string
      ops.exec.strings.codec.asText)
    (fun t u result => (Completion.normal (.template t),u) = result) out

theorem prepare_iff : prepare ops h value = some out ↔ Prepared ops h value out := by
  unfold prepare Prepared
  split
  · exact ⟨Option.some.inj,congrArg some⟩
  · exact Outcome.after_iff (fun _ => Strings.coerce_iff)
      fun _ _ => ⟨Option.some.inj,congrArg some⟩

def finish (render : Renderer S) (mode : Mode) (s : Text) :
    Results → Heap S → Option (Outcome S Value)
  | [],h => some (.normal (.primitive (.text s)),h)
  | i :: rest,h => after (render mode s i rest h)
      fun result t => some (.normal (.primitive (.text result)),t)

def Finished (render : Renderer S) (mode : Mode) (s : Text) :
    Results → Heap S → Outcome S Value → Prop
  | [],h,out => (Completion.normal (.primitive (.text s)),h) = out
  | i :: rest,h,out => Then (render mode s i rest h)
      (fun result t value => (Completion.normal (.primitive (.text result)),t) = value) out

theorem finish_iff : finish render mode s results h = some out ↔
    Finished render mode s results h out := by
  cases results with
  | nil => exact ⟨Option.some.inj,congrArg some⟩
  | cons => exact Outcome.then_iff fun _ _ => ⟨Option.some.inj,congrArg some⟩

def noHits : Renderer S := fun _ _ _ _ _ => none

theorem no_hits : finish (S := S) noHits mode s results h = some out ↔
    results = [] ∧ out = (.normal (.primitive (.text s)),h) := by
  cases results with
  | nil =>
    constructor
    · intro hit;cases hit;exact ⟨rfl,rfl⟩
    · rintro ⟨_,rfl⟩;rfl
  | cons =>
    constructor
    · intro hit;cases hit
    · rintro ⟨eq,_⟩;cases eq

def gather (ops : Ops S) (render : Renderer S) (i : ObjectId) (s : Text)
    (mode : Mode) (flags : Text) (h : Heap S) :=
  after (scan ops.exec (request i s flags) (ops.budget s) h) (finish render mode s)

def Gathered (ops : Ops S) (render : Renderer S) (i : ObjectId) (s : Text)
    (mode : Mode) (flags : Text) (h : Heap S) :=
  Follows (Scanned ops.exec (request i s flags) (ops.budget s) h) (Finished render mode s)

theorem gather_iff : gather ops render i s mode flags h = some out ↔
    Gathered ops render i s mode flags h out :=
  Outcome.after_iff (fun _ => scan_iff) fun _ _ => finish_iff

theorem unchanged (done : Gathered ops noHits i s mode flags h (.normal v,t)) :
    Scanned ops.exec (request i s flags) (ops.budget s) h (.normal [],t) ∧
    v = .primitive (.text s) := by
  cases done with
  | normal got final =>
    obtain ⟨rfl,eq⟩ := no_hits.mp (finish_iff.mpr final)
    cases eq
    exact ⟨got,rfl⟩

end JsProof.Objects.RegExpReplace
