import FlowLinear
import FlowClassEvents
import Test262AsyncSourceText

/-!
Prepare function source slots before the assertion pass. Dynamic
creation checks the formal parameters and body as separate parses.
The available-source branch and string-compilation permission are the
same host assumptions as in the source model.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncSourceTextComposition
open AsyncSourceText (Definition Binding Assertion Policy Address)
open Values (Text)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

abbrev Cell := String × Text

structure World where
  functions : List Cell := []
  observations : List Cell := []

abbrev Code := Flow.Linear.Code World

def actual (b : Binding) : Cell := (b.name,b.value.source)
def claim (a : Assertion) : Cell := (a.name,a.expected)

def formals (d : AsyncSourceText.Dynamic) : Bool :=
  decide (AsyncSourceText.compile d.parameters =
    some [.word "a",.comma,.word "b",.comma,.word "c"])

def body (d : AsyncSourceText.Dynamic) : Bool :=
  let ts := AsyncSourceText.compile d.block
  decide (ts = some [.semi]) ||
    (decide (d.fn = .generator) && decide (ts = some [.word "yield",.word "yield",.semi]))

def resolve : Definition → Code Text
  | .literal s => .done s
  | .method own request s =>
    .read fun _ => insist (decide (own = request)) (.done s)
  | .dynamic d =>
    .read fun _ => insist (formals d) <|
      .read fun _ => insist (body d) (.done d.source)

def declare (b : Binding) : Code Cell :=
  (resolve b.value).bind fun source => .read fun h =>
    let cell := (b.name,source)
    .write {h with functions := h.functions ++ [cell]} (.done cell)

def allocate (bs : List Binding) := Flow.Events.compile declare bs

theorem resolve_eq (d : Definition) (s : World) :
    effect (resolve d) s = (AsyncSourceText.stringify d).map fun text => (text,s) := by
  cases d with
  | literal => rfl
  | method own req text =>
    rw [resolve,effect,AsyncSourceText.stringify,Definition.available]
    cases decide (own = req) <;> rfl
  | dynamic d =>
    rw [resolve,effect,AsyncSourceText.stringify]
    change _ = (if formals d && body d then some d.source else none).map _
    cases formals d <;> cases body d <;> rfl

theorem resolve_iff {d : Definition} {text : Text} {s t : World} :
    Runs machine (resolve d) s text t ↔ AsyncSourceText.stringify d = some text ∧ s = t := by
  rw [Flow.Linear.runs_iff,resolve_eq]
  cases AsyncSourceText.stringify d with
  | none =>
    constructor
    · intro bad; cases bad
    · intro bad; cases bad.1
  | some result =>
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨h,rfl⟩; cases h; rfl

theorem method {own req : Address} {text view : Text} {s t : World} :
    Runs machine (resolve (.method own req text)) s view t ↔
      (own = req ∧ text = view) ∧ s = t := by
  rw [resolve_iff,AsyncSourceText.method_iff]

theorem dynamic {d : AsyncSourceText.Dynamic} {view : Text} {s t : World} :
    Runs machine (resolve (.dynamic d)) s view t ↔
      (AsyncSourceText.compile d.parameters =
        some [.word "a",.comma,.word "b",.comma,.word "c"] ∧
       (AsyncSourceText.compile d.block = some [.semi] ∨
        d.fn = .generator ∧ AsyncSourceText.compile d.block =
          some [.word "yield",.word "yield",.semi]) ∧ d.source = view) ∧ s = t := by
  rw [resolve_iff,AsyncSourceText.dynamic_iff]

theorem declare_iff {b : Binding} {s t : World} {v : Cell} :
    Runs machine (declare b) s v t ↔ b.value.available = true ∧
      v = actual b ∧ t = {s with functions := s.functions ++ [v]} := by
  rw [declare,Runs.bind_iff]
  constructor
  · rintro ⟨text,mid,ready,done⟩
    rw [resolve_iff,AsyncSourceText.stringify_iff] at ready
    obtain ⟨⟨ok,rfl⟩,rfl⟩ := ready
    rw [Runs.read_iff,Runs.write_iff] at done
    cases done
    exact ⟨ok,rfl,rfl⟩
  · rintro ⟨ok,rfl,rfl⟩
    exact ⟨_,_,resolve_iff.mpr ⟨AsyncSourceText.stringify_iff.mpr ⟨ok,rfl⟩,rfl⟩,
      .read (.write .done)⟩

end JsProof.Test262.AsyncSourceTextComposition
